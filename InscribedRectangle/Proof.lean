/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import InscribedRectangle.Defs
import Mathlib

/-!
# Proof of Vaughan's Inscribed Rectangle Theorem

We prove `InscribedSquare.exists_inscribed_rectangle`: every Jordan curve `γ : Circle → ℝ²`
admits an inscribed rectangle.

## Proof outline
1. **Vaughan's embedding of `ℝP²` into `ℝ³`**: Assuming for contradiction that `γ` admits no
   inscribed rectangle, Vaughan's midpoint-and-distance map on the Möbius strip of unordered
   pairs on `Circle`, capped with a cone in the lower half-space, defines a continuous map
   `h : S² → ℝ³` satisfying `h (-p) = h p` and `h p = h q → p = q ∨ p = -q`.
2. **`Q₁₆`-equivariant map `S³ → S²`**: Using the orthogonal frame `(q i q⁻¹, q j q⁻¹)` for
   unit quaternions `q ∈ S³`, the normalized difference `f q = (h (u q) - h (v q)) / ‖...‖`
   is continuous and satisfies `f (q * ι g) = (-1)^(χ g) • f q` for all `g ∈ Q₁₆`, where
   `Q₁₆` is the generalized quaternion group of order 16 and `χ : Q₁₆ → ZMod 2` is the
   character vanishing on `Q₈`.
3. **Combinatorial obstruction (`c³ ≠ 0` in `H³(S³/Q₁₆; ℤ/2)`)**: By uniform continuity of `f`
   on compact `S³`, `f` induces a `Q₁₆`-invariant 3-coloring `k : S³ → Fin 3` and a
   `χ`-equivariant sign `s : S³ → ZMod 2` such that nearby points of equal color share the same
   sign. Pulling `(k, s)` back to an iterated barycentric subdivision `sd^N (sd J)` of the
   `Q₁₆`-invariant join `J = C₈ * C₈'` of two regular octagons in `ℝ⁴`, we show that the mod-2
   cup-cube sum `I(K, s, ord) ∈ ZMod 2`:
   - is independent of the equivariant sign `s` (via an explicit cochain primitive),
   - is independent of the orbit ordering `ord` (via adjacent orbit swaps and the even-link
     property),
   - is invariant under barycentric subdivision `sd`,
   - equals `1` on the base complex `K₁ = sd J` (verified directly on its 96 tetrahedron orbits),
   - yet equals `0` on `sd^N K₁` for `N` large enough by the pigeonhole principle on 4 vertices
     in 3 colors — contradiction.
-/

noncomputable section

open scoped Real EuclideanGeometry
open Topology Finset

namespace InscribedRectangleProof

/- ### Section 1: The group `Q₁₆` and quaternion arithmetic on `ℝ⁴` -/

/-- The generalized quaternion group `Q₁₆` of order 16, parametrized as two octagons
`false` (`u_m = exp(m π k / 4)`) and `true` (`v_n = i exp(-n π k / 4)`). -/
structure Q16 where
  side : Bool
  idx : ZMod 8
  deriving DecidableEq

instance : Fintype Q16 :=
  Fintype.ofEquiv (Bool × ZMod 8)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => (g.side, g.idx)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

def Q16.mul (g h : Q16) : Q16 :=
  match g.side, h.side with
  | false, false => ⟨false, g.idx + h.idx⟩
  | false, true  => ⟨true,  g.idx + h.idx⟩
  | true,  false => ⟨true,  g.idx - h.idx⟩
  | true,  true  => ⟨false, g.idx - h.idx + 4⟩

def Q16.inv (g : Q16) : Q16 :=
  match g.side with
  | false => ⟨false, -g.idx⟩
  | true  => ⟨true,  g.idx + 4⟩

instance : One Q16 := ⟨⟨false, 0⟩⟩
instance : Mul Q16 := ⟨Q16.mul⟩
instance : Inv Q16 := ⟨Q16.inv⟩

instance : Group Q16 where
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

lemma Q16.one_def : (1 : Q16) = ⟨false, 0⟩ := rfl
lemma Q16.mul_def (g h : Q16) : g * h = Q16.mul g h := rfl

/-- The character `χ : Q₁₆ → ZMod 2` with kernel `Q₈ = {g | g.idx is even}`. -/
def Q16.chi (g : Q16) : ZMod 2 := (g.idx.val : ZMod 2)

lemma Q16.chi_one : Q16.chi 1 = 0 := by decide

lemma Q16.chi_mul (g h : Q16) : Q16.chi (g * h) = Q16.chi g + Q16.chi h := by
  revert g h; decide

lemma Q16.chi_inv (g : Q16) : Q16.chi g⁻¹ = Q16.chi g := by
  revert g; decide

/-- Quaternion space `ℝ⁴ = EuclideanSpace ℝ (Fin 4)`. -/
abbrev Quat := EuclideanSpace ℝ (Fin 4)

/-- Construct a quaternion from its four real coordinates `(a, b, c, d) = a + b i + c j + d k`. -/
def mkQ (a b c d : ℝ) : Quat :=
  WithLp.toLp 2 ![a, b, c, d]

@[simp] lemma mkQ_0 (a b c d : ℝ) : mkQ a b c d 0 = a := rfl
@[simp] lemma mkQ_1 (a b c d : ℝ) : mkQ a b c d 1 = b := rfl
@[simp] lemma mkQ_2 (a b c d : ℝ) : mkQ a b c d 2 = c := rfl
@[simp] lemma mkQ_3 (a b c d : ℝ) : mkQ a b c d 3 = d := rfl

/-- Quaternion multiplication on `Quat`. -/
def qmul (p q : Quat) : Quat :=
  mkQ
    (p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3)
    (p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2)
    (p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1)
    (p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0)

lemma qmul_assoc (p q r : Quat) : qmul (qmul p q) r = qmul p (qmul q r) := by
  ext i
  fin_cases i <;> simp [qmul, mkQ] <;> ring

lemma qmul_add_left (p₁ p₂ q : Quat) : qmul (p₁ + p₂) q = qmul p₁ q + qmul p₂ q := by
  ext i
  fin_cases i <;> simp [qmul, mkQ] <;> ring

lemma qmul_smul_left (t : ℝ) (p q : Quat) : qmul (t • p) q = t • qmul p q := by
  ext i
  fin_cases i <;> simp [qmul, mkQ] <;> ring

lemma qmul_sum_left {α : Type*} (s : Finset α) (f : α → Quat) (q : Quat) :
    qmul (∑ x ∈ s, f x) q = ∑ x ∈ s, qmul (f x) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    fin_cases i <;> simp [qmul, mkQ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, qmul_add_left, ih, Finset.sum_insert ha]

lemma quat_norm_sq (p : Quat) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_four]

lemma qmul_norm (p q : Quat) : ‖qmul p q‖ = ‖p‖ * ‖q‖ := by
  have h1 : 0 ≤ ‖qmul p q‖ := norm_nonneg _
  have h2 : 0 ≤ ‖p‖ * ‖q‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs ‖qmul p q‖, sq_abs (‖p‖ * ‖q‖),
    show ‖qmul p q‖ ^ 2 = (‖p‖ * ‖q‖) ^ 2 by
      rw [mul_pow, quat_norm_sq, quat_norm_sq, quat_norm_sq]
      simp [qmul, mkQ]
      ring]

lemma cos_zmod8 (k : ℤ) :
    Real.cos (((k : ZMod 8).val : ℝ) * Real.pi / 4) = Real.cos ((k : ℝ) * Real.pi / 4) := by
  have hmod : (((k : ZMod 8).val : ℤ) : ZMod 8) = (k : ZMod 8) := by simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
  obtain ⟨m, hm⟩ := hmod
  have hreal : ((k : ZMod 8).val : ℝ) = (k : ℝ) - 8 * (m : ℝ) := by
    have : (k : ℤ) - ((k : ZMod 8).val : ℤ) = 8 * m := hm
    have hcast : ((k : ℤ) - ((k : ZMod 8).val : ℤ) : ℝ) = ((8 * m : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  rw [hreal]
  have harg : ((k : ℝ) - 8 * (m : ℝ)) * Real.pi / 4 =
      (k : ℝ) * Real.pi / 4 + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

lemma sin_zmod8 (k : ℤ) :
    Real.sin (((k : ZMod 8).val : ℝ) * Real.pi / 4) = Real.sin ((k : ℝ) * Real.pi / 4) := by
  have hmod : (((k : ZMod 8).val : ℤ) : ZMod 8) = (k : ZMod 8) := by simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
  obtain ⟨m, hm⟩ := hmod
  have hreal : ((k : ZMod 8).val : ℝ) = (k : ℝ) - 8 * (m : ℝ) := by
    have : (k : ℤ) - ((k : ZMod 8).val : ℤ) = 8 * m := hm
    have hcast : ((k : ℤ) - ((k : ZMod 8).val : ℤ) : ℝ) = ((8 * m : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  rw [hreal]
  have harg : ((k : ℝ) - 8 * (m : ℝ)) * Real.pi / 4 =
      (k : ℝ) * Real.pi / 4 + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Embedding of `Q₁₆` into unit quaternions `S³ ⊂ ℝ⁴`. -/
def Q16.toQuat (g : Q16) : Quat :=
  match g.side with
  | false => mkQ (Real.cos (g.idx.val * Real.pi / 4)) 0 0 (Real.sin (g.idx.val * Real.pi / 4))
  | true  => mkQ 0 (Real.cos (g.idx.val * Real.pi / 4)) (Real.sin (g.idx.val * Real.pi / 4)) 0

lemma Q16.toQuat_norm (g : Q16) : ‖g.toQuat‖ = 1 := by
  have h0 : 0 ≤ ‖g.toQuat‖ := norm_nonneg _
  have hsq : ‖g.toQuat‖ ^ 2 = 1 := by
    rw [quat_norm_sq]
    cases hs : g.side <;> simp [Q16.toQuat, hs, Real.cos_sq_add_sin_sq]
  nlinarith

lemma Q16.toQuat_one : (1 : Q16).toQuat = mkQ 1 0 0 0 := by
  rw [Q16.one_def]
  ext i
  fin_cases i <;> simp [Q16.toQuat, mkQ]

lemma Q16.toQuat_mul (g h : Q16) : (g * h).toQuat = qmul g.toQuat h.toQuat := by
  obtain ⟨sg, mg⟩ := g
  obtain ⟨sh, mh⟩ := h
  have hadd_c : Real.cos (((mg + mh : ZMod 8).val : ℝ) * Real.pi / 4) =
      Real.cos ((mg.val : ℝ) * Real.pi / 4 + (mh.val : ℝ) * Real.pi / 4) := by
    have := cos_zmod8 ((mg.val : ℤ) + (mh.val : ℤ))
    have hz : (((mg.val : ℤ) + (mh.val : ℤ) : ℤ) : ZMod 8) = mg + mh := by simp
    rw [hz] at this
    rw [this]; congr 1; push_cast; ring
  have hadd_s : Real.sin (((mg + mh : ZMod 8).val : ℝ) * Real.pi / 4) =
      Real.sin ((mg.val : ℝ) * Real.pi / 4 + (mh.val : ℝ) * Real.pi / 4) := by
    have := sin_zmod8 ((mg.val : ℤ) + (mh.val : ℤ))
    have hz : (((mg.val : ℤ) + (mh.val : ℤ) : ℤ) : ZMod 8) = mg + mh := by simp
    rw [hz] at this
    rw [this]; congr 1; push_cast; ring
  have hsub_c : Real.cos (((mg - mh : ZMod 8).val : ℝ) * Real.pi / 4) =
      Real.cos ((mg.val : ℝ) * Real.pi / 4 - (mh.val : ℝ) * Real.pi / 4) := by
    have := cos_zmod8 ((mg.val : ℤ) - (mh.val : ℤ))
    have hz : (((mg.val : ℤ) - (mh.val : ℤ) : ℤ) : ZMod 8) = mg - mh := by simp
    rw [hz] at this
    rw [this]; congr 1; push_cast; ring
  have hsub_s : Real.sin (((mg - mh : ZMod 8).val : ℝ) * Real.pi / 4) =
      Real.sin ((mg.val : ℝ) * Real.pi / 4 - (mh.val : ℝ) * Real.pi / 4) := by
    have := sin_zmod8 ((mg.val : ℤ) - (mh.val : ℤ))
    have hz : (((mg.val : ℤ) - (mh.val : ℤ) : ℤ) : ZMod 8) = mg - mh := by simp
    rw [hz] at this
    rw [this]; congr 1; push_cast; ring
  have hsub4_c : Real.cos (((mg - mh + 4 : ZMod 8).val : ℝ) * Real.pi / 4) =
      -Real.cos ((mg.val : ℝ) * Real.pi / 4 - (mh.val : ℝ) * Real.pi / 4) := by
    have := cos_zmod8 ((mg.val : ℤ) - (mh.val : ℤ) + 4)
    have hz : (((mg.val : ℤ) - (mh.val : ℤ) + 4 : ℤ) : ZMod 8) = mg - mh + 4 := by simp
    rw [hz] at this
    rw [this]
    have harg : (((mg.val : ℤ) - (mh.val : ℤ) + 4 : ℤ) : ℝ) * Real.pi / 4 =
        ((mg.val : ℝ) * Real.pi / 4 - (mh.val : ℝ) * Real.pi / 4) + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi]
  have hsub4_s : Real.sin (((mg - mh + 4 : ZMod 8).val : ℝ) * Real.pi / 4) =
      -Real.sin ((mg.val : ℝ) * Real.pi / 4 - (mh.val : ℝ) * Real.pi / 4) := by
    have := sin_zmod8 ((mg.val : ℤ) - (mh.val : ℤ) + 4)
    have hz : (((mg.val : ℤ) - (mh.val : ℤ) + 4 : ℤ) : ZMod 8) = mg - mh + 4 := by simp
    rw [hz] at this
    rw [this]
    have harg : (((mg.val : ℤ) - (mh.val : ℤ) + 4 : ℤ) : ℝ) * Real.pi / 4 =
        ((mg.val : ℝ) * Real.pi / 4 - (mh.val : ℝ) * Real.pi / 4) + Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_pi]
  rw [Q16.mul_def]
  cases sg <;> cases sh <;>
    simp only [Q16.mul, Q16.toQuat, qmul, mkQ_0, mkQ_1, mkQ_2, mkQ_3]
  · congr 1
    · rw [hadd_c, Real.cos_add]; ring
    · ring
    · ring
    · rw [hadd_s, Real.sin_add]; ring
  · congr 1
    · ring
    · rw [hadd_c, Real.cos_add]; ring
    · rw [hadd_s, Real.sin_add]; ring
    · ring
  · congr 1
    · ring
    · rw [hsub_c, Real.cos_sub]; ring
    · rw [hsub_s, Real.sin_sub]; ring
    · ring
  · congr 1
    · rw [hsub4_c, Real.cos_sub]; ring
    · ring
    · ring
    · rw [hsub4_s, Real.sin_sub]; ring

lemma qmul_one (p : Quat) : qmul p (1 : Q16).toQuat = p := by
  rw [Q16.toQuat_one]
  ext i
  fin_cases i <;> simp [qmul, mkQ]

/-- The two generators `i = ⟨true, 0⟩` and `r = ⟨true, 1⟩` generate all of `Q₁₆`. -/
def Q16.genI : Q16 := ⟨true, 0⟩
def Q16.genR : Q16 := ⟨true, 1⟩

lemma Q16.genI_toQuat : Q16.genI.toQuat = mkQ 0 1 0 0 := by
  ext i; fin_cases i <;> simp [Q16.genI, Q16.toQuat, mkQ]

lemma Q16.genR_toQuat : Q16.genR.toQuat = mkQ 0 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) 0 := by
  have h1 : ((1 : ZMod 8).val : ℝ) = 1 := by
    rw [show (1 : ZMod 8).val = 1 from rfl]; norm_num
  simp only [Q16.genR, Q16.toQuat, h1, one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Any property on `Q₁₆` closed under right multiplication by `genI` and `genR` holds for all
elements of `Q₁₆`. -/
lemma Q16.induction_gen {P : Q16 → Prop} (h1 : P 1)
    (hI : ∀ g, P g → P (g * Q16.genI))
    (hR : ∀ g, P g → P (g * Q16.genR)) : ∀ g : Q16, P g := by
  have hA : ∀ g, P g → P (g * (Q16.genI * Q16.genR)) := fun g hg => by
    rw [← mul_assoc]; exact hR _ (hI _ hg)
  have h0 : P ⟨false, 0⟩ := h1
  have h3 : P ⟨false, 3⟩ := hA _ h0
  have h6 : P ⟨false, 6⟩ := hA _ h3
  have h1' : P ⟨false, 1⟩ := hA _ h6
  have h4 : P ⟨false, 4⟩ := hA _ h1'
  have h7 : P ⟨false, 7⟩ := hA _ h4
  have h2 : P ⟨false, 2⟩ := hA _ h7
  have h5 : P ⟨false, 5⟩ := hA _ h2
  have hF : ∀ m : ZMod 8, P ⟨false, m⟩ := fun m => by
    fin_cases m <;> assumption
  intro ⟨s, m⟩
  cases s
  · exact hF m
  · have hEq : (⟨true, m⟩ : Q16) = ⟨false, m - 1⟩ * Q16.genR := by
      simp [Q16.mul_def, Q16.mul, Q16.genR]
    rw [hEq]
    exact hR _ (hF (m - 1))

/- ### Section 2: Vaughan's embedding `S² → ℝ³`, `Q₁₆`-equivariant map `S³ → S²`, and `(k, s)` -/

/-- `ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma mkR3_0 (x y z : ℝ) : mkR3 x y z 0 = x := rfl
@[simp] lemma mkR3_1 (x y z : ℝ) : mkR3 x y z 1 = y := rfl
@[simp] lemma mkR3_2 (x y z : ℝ) : mkR3 x y z 2 = z := rfl

lemma r3_ext {p q : R3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

lemma r3_norm_sq (p : R3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

/-- Convert a complex number of norm `1` to `Circle` (defaulting to `1` otherwise). -/
def toCircle (c : ℂ) : Circle :=
  open Classical in
  if h : c ∈ Submonoid.unitSphere ℂ then ⟨c, h⟩ else 1

lemma toCircle_coe {c : ℂ} (hc : ‖c‖ = 1) : ((toCircle c : Circle) : ℂ) = c := by
  classical
  have hm : c ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.mpr hc
  simp [toCircle, hm]

lemma continuousOn_toCircle {X : Type*} [TopologicalSpace X] {s : Set X} {g : X → ℂ}
    (hg : ContinuousOn g s) (hnorm : ∀ x ∈ s, ‖g x‖ = 1) :
    ContinuousOn (fun x => toCircle (g x)) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous (fun x : s => (⟨g x.1, mem_sphere_zero_iff_norm.mpr (hnorm x.1 x.2)⟩ : Circle)) :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hg) _
  refine h1.congr fun x => ?_
  ext
  exact (toCircle_coe (hnorm x.1 x.2)).symm

/-- Projection of the `(x, y)` coordinates of `p ∈ ℝ³` to `ℂ`. -/
def xyComplex (p : R3) : ℂ := ⟨p 0, p 1⟩

lemma xyComplex_eq (p : R3) : xyComplex p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [xyComplex]

lemma continuous_xyComplex : Continuous xyComplex := by
  have heq : xyComplex = fun p : R3 => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := funext xyComplex_eq
  rw [heq]
  exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)

lemma norm_xyComplex_sq (p : R3) : ‖xyComplex p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [xyComplex, sq]

lemma xyComplex_neg (p : R3) : xyComplex (-p) = -xyComplex p := by
  apply Complex.ext <;> simp [xyComplex]

/-- Normalized `(x, y)` unit vector in `ℂ`. -/
def wHat (p : R3) : ℂ := xyComplex p / (‖xyComplex p‖ : ℂ)

lemma norm_wHat {p : R3} (hw : xyComplex p ≠ 0) : ‖wHat p‖ = 1 := by
  simp only [wHat, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr hw)

lemma wHat_neg (p : R3) : wHat (-p) = -wHat p := by
  simp [wHat, xyComplex_neg, neg_div]

lemma continuousOn_wHat {s : Set R3} (hs : ∀ p ∈ s, xyComplex p ≠ 0) :
    ContinuousOn wHat s := by
  refine continuous_xyComplex.continuousOn.div ?_ fun p hp => ?_
  · exact (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_xyComplex)).continuousOn
  · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hs p hp))

/-- The two circle points `u(p), v(p)` in the equatorial band `|p 2| ≤ 1/2`. -/
def eqU (p : R3) : Circle :=
  toCircle (wHat p * Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)))

def eqV (p : R3) : Circle :=
  toCircle (-wHat p * Complex.exp (Complex.I * (-(Real.pi * p 2) : ℝ)))

lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

lemma eqU_coe {p : R3} (hw : xyComplex p ≠ 0) :
    ((eqU p : Circle) : ℂ) = wHat p * Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)) := by
  apply toCircle_coe
  rw [norm_mul, norm_wHat hw, one_mul]
  exact norm_exp_I_mul_real (Real.pi * p 2)

lemma eqV_coe {p : R3} (hw : xyComplex p ≠ 0) :
    ((eqV p : Circle) : ℂ) = -wHat p * Complex.exp (Complex.I * (-(Real.pi * p 2) : ℝ)) := by
  apply toCircle_coe
  rw [norm_mul, norm_neg, norm_wHat hw, one_mul]
  exact norm_exp_I_mul_real (-(Real.pi * p 2))

lemma eqU_neg {p : R3} (hw : xyComplex p ≠ 0) : eqU (-p) = eqV p := by
  have hw' : xyComplex (-p) ≠ 0 := by rw [xyComplex_neg]; exact neg_ne_zero.mpr hw
  ext
  rw [eqU_coe hw', eqV_coe hw, wHat_neg]
  simp [mul_neg]

lemma eqV_neg {p : R3} (hw : xyComplex p ≠ 0) : eqV (-p) = eqU p := by
  have h := eqU_neg (p := -p) (by rw [xyComplex_neg]; exact neg_ne_zero.mpr hw)
  rw [neg_neg] at h
  exact h.symm

lemma eqU_at_half {p : R3} (hw : xyComplex p ≠ 0) (hz : p 2 = 1 / 2) :
    eqU p = toCircle (Complex.I * wHat p) := by
  ext
  rw [eqU_coe hw, toCircle_coe (by rw [norm_mul, Complex.norm_I, one_mul, norm_wHat hw])]
  rw [hz]
  have harg : Complex.I * (↑(Real.pi * (1 / 2 : ℝ)) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_div_two_mul_I, mul_comm]

lemma eqV_at_half {p : R3} (hw : xyComplex p ≠ 0) (hz : p 2 = 1 / 2) :
    eqV p = toCircle (Complex.I * wHat p) := by
  ext
  rw [eqV_coe hw, toCircle_coe (by rw [norm_mul, Complex.norm_I, one_mul, norm_wHat hw])]
  rw [hz]
  have harg : Complex.I * (↑(-(Real.pi * (1 / 2 : ℝ))) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  have hinv : Complex.I⁻¹ = -Complex.I := Complex.inv_I
  rw [hinv]
  ring

/-- Equatorial formula for Vaughan's map. -/
def vaughanEq (γ : Circle → ℝ²) (p : R3) : R3 :=
  let mid : ℝ² := (1 / 2 : ℝ) • (γ (eqU p) + γ (eqV p))
  mkR3 (mid 0) (mid 1) (dist (γ (eqU p)) (γ (eqV p)))

/-- North polar cap formula (`p 2 ≥ 1/2`), forming a cone down to `(0, 0, -1/2)`. -/
def vaughanNorth (γ : Circle → ℝ²) (p : R3) : R3 :=
  if xyComplex p = 0 then
    mkR3 0 0 (1 / 2 - p 2)
  else
    let pt : ℝ² := (2 * (1 - p 2)) • γ (toCircle (Complex.I * wHat p))
    mkR3 (pt 0) (pt 1) (1 / 2 - p 2)

/-- Vaughan's map `S² → ℝ³`: Möbius strip in `{z ≥ 0}` glued to a cone in `{z ≤ 0}`. -/
def vaughanH (γ : Circle → ℝ²) (p : R3) : R3 :=
  if p 2 > 1 / 2 then vaughanNorth γ p
  else if p 2 < -(1 / 2) then vaughanNorth γ (-p)
  else vaughanEq γ p

lemma xyComplex_ne_zero_of_sphere {p : R3} (hp : ‖p‖ = 1) (hz : |p 2| < 1) :
    xyComplex p ≠ 0 := by
  intro h
  have h0 : ‖xyComplex p‖ ^ 2 = 0 := by simp [h]
  rw [norm_xyComplex_sq] at h0
  have hsq := r3_norm_sq p
  rw [hp] at hsq
  have habs : p 2 ^ 2 < 1 := by
    nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
  linarith

lemma vaughanEq_neg (γ : Circle → ℝ²) {p : R3} (hw : xyComplex p ≠ 0) :
    vaughanEq γ (-p) = vaughanEq γ p := by
  simp only [vaughanEq, eqU_neg hw, eqV_neg hw, add_comm (γ (eqV p)), dist_comm (γ (eqV p))]

lemma vaughanEq_eq_north_at_half (γ : Circle → ℝ²) {p : R3} (hw : xyComplex p ≠ 0)
    (hz : p 2 = 1 / 2) :
    vaughanEq γ p = vaughanNorth γ p := by
  simp only [vaughanEq, vaughanNorth, hw, ↓reduceIte, eqU_at_half hw hz, eqV_at_half hw hz, hz,
    dist_self]
  have h1 : (1 / 2 : ℝ) • (γ (toCircle (Complex.I * wHat p)) + γ (toCircle (Complex.I * wHat p))) =
      γ (toCircle (Complex.I * wHat p)) := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  have h2 : (2 * (1 - (1 / 2 : ℝ))) • γ (toCircle (Complex.I * wHat p)) =
      γ (toCircle (Complex.I * wHat p)) := by norm_num
  rw [h1, h2]
  norm_num

lemma vaughanH_neg (γ : Circle → ℝ²) {p : R3} (hp : ‖p‖ = 1) :
    vaughanH γ (-p) = vaughanH γ p := by
  unfold vaughanH
  have hneg2 : (-p) 2 = -(p 2) := rfl
  rw [hneg2, neg_neg]
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals try linarith
  all_goals try rfl
  have habs : |p 2| < 1 := by rw [abs_lt]; constructor <;> linarith
  exact vaughanEq_neg γ (xyComplex_ne_zero_of_sphere hp habs)

lemma continuousOn_mkR3 {X : Type*} [TopologicalSpace X] {s : Set X} {a b c : X → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s) :
    ContinuousOn (fun x => mkR3 (a x) (b x) (c x)) s := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

lemma continuousOn_vaughanEq {γ : Circle → ℝ²} (hγ : Continuous γ) :
    ContinuousOn (vaughanEq γ) {p : R3 | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2} := by
  have hw : ∀ p ∈ {p : R3 | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2}, xyComplex p ≠ 0 := fun p ⟨hp, hz⟩ =>
    xyComplex_ne_zero_of_sphere hp (by linarith)
  have hU : ContinuousOn eqU {p : R3 | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2} := by
    apply continuousOn_toCircle
    · refine (continuousOn_wHat hw).mul ?_
      refine Complex.continuous_exp.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      exact continuous_const.continuousOn.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).continuousOn
    · intro p hp
      rw [norm_mul, norm_wHat (hw p hp), one_mul]
      exact norm_exp_I_mul_real _
  have hV : ContinuousOn eqV {p : R3 | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2} := by
    apply continuousOn_toCircle
    · refine (continuousOn_wHat hw).neg.mul ?_
      refine Complex.continuous_exp.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      exact continuous_const.continuousOn.mul
        (Complex.continuous_ofReal.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2)).neg).continuousOn
    · intro p hp
      rw [norm_mul, norm_neg, norm_wHat (hw p hp), one_mul]
      exact norm_exp_I_mul_real _
  have hγU : ContinuousOn (fun p => γ (eqU p)) {p : R3 | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2} :=
    hγ.comp_continuousOn hU
  have hγV : ContinuousOn (fun p => γ (eqV p)) {p : R3 | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2} :=
    hγ.comp_continuousOn hV
  have hmid : ContinuousOn (fun p => (1 / 2 : ℝ) • (γ (eqU p) + γ (eqV p)))
      {p : R3 | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2} :=
    (continuousOn_const (c := (1 / 2 : ℝ))).smul (hγU.add hγV)
  exact continuousOn_mkR3
    ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hmid)
    ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hmid)
    (continuous_dist.comp_continuousOn (hγU.prodMk hγV))

lemma continuousOn_vaughanNorth {γ : Circle → ℝ²} (hγ : Continuous γ) :
    ContinuousOn (vaughanNorth γ) {p : R3 | ‖p‖ = 1 ∧ 1 / 2 ≤ p 2} := by
  -- Obtain a uniform norm bound `M` on `γ` since `Circle` is compact.
  have hM : ∃ M : ℝ, 0 < M ∧ ∀ t : Circle, ‖γ t‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hγ.continuousOn
    refine ⟨max M 1, by positivity, fun t => le_trans (hM t (Set.mem_univ t)) (le_max_left _ _)⟩
  obtain ⟨M, hMpos, hMbound⟩ := hM
  intro p hp
  by_cases hw : xyComplex p = 0
  · -- Continuity at the north pole `(0, 0, 1)`.
    have hp2 : p 2 = 1 := by
      have h0 : ‖xyComplex p‖ ^ 2 = 0 := by simp [hw]
      rw [norm_xyComplex_sq] at h0
      have hsq := r3_norm_sq p
      rw [hp.1] at hsq
      nlinarith [hp.2]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / (4 * M + 2)), by positivity, fun q hq hdist => ?_⟩
    have hq2_sub : |q 2 - p 2| < min (1 / 2) (ε / (4 * M + 2)) := by
      calc |q 2 - p 2| = ‖(q - p) 2‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) 2
        _ = dist q p := (dist_eq_norm q p).symm
        _ < _ := hdist
    have hq2_dist : |1 - q 2| < ε / (4 * M + 2) := by
      have h1 : |q 2 - 1| < ε / (4 * M + 2) := by
        rw [← hp2]; exact lt_of_lt_of_le hq2_sub (min_le_right _ _)
      rwa [abs_sub_comm] at h1
    have hdiff : ‖vaughanNorth γ q - vaughanNorth γ p‖ ≤ (2 * M + 1) * |1 - q 2| := by
      have hpval : vaughanNorth γ p = mkR3 0 0 (-(1 / 2)) := by
        simp only [vaughanNorth, hw, ↓reduceIte, hp2]; congr 1; ring
      rw [hpval]
      by_cases hqw : xyComplex q = 0
      · simp only [vaughanNorth, hqw, ↓reduceIte]
        have hsq : ‖mkR3 0 0 (1 / 2 - q 2) - mkR3 0 0 (-(1 / 2))‖ ^ 2 = (1 - q 2) ^ 2 := by
          rw [r3_norm_sq]; simp [mkR3]; ring
        have hnorm : ‖mkR3 0 0 (1 / 2 - q 2) - mkR3 0 0 (-(1 / 2))‖ = |1 - q 2| := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
        rw [hnorm]
        nlinarith [abs_nonneg (1 - q 2)]
      · simp only [vaughanNorth, hqw, ↓reduceIte]
        set c := toCircle (Complex.I * wHat q)
        have hc : ‖γ c‖ ≤ M := hMbound c
        have hγsq : (γ c 0) ^ 2 + (γ c 1) ^ 2 ≤ M ^ 2 := by
          have h2 : ‖γ c‖ ^ 2 = (γ c 0) ^ 2 + (γ c 1) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
            simp [Fin.sum_univ_two]
          rw [← h2]
          nlinarith [norm_nonneg (γ c)]
        have hsq : ‖mkR3 (((2 * (1 - q 2)) • γ c) 0) (((2 * (1 - q 2)) • γ c) 1) (1 / 2 - q 2) -
            mkR3 0 0 (-(1 / 2))‖ ^ 2 ≤ ((2 * M + 1) * |1 - q 2|) ^ 2 := by
          rw [r3_norm_sq]
          simp only [PiLp.sub_apply, mkR3_0, mkR3_1, mkR3_2, PiLp.smul_apply, smul_eq_mul,
            sub_zero, sub_neg_eq_add]
          have h1 : (2 * (1 - q 2) * γ c 0) ^ 2 + (2 * (1 - q 2) * γ c 1) ^ 2 +
              (1 / 2 - q 2 + 1 / 2) ^ 2 =
              (4 * ((γ c 0) ^ 2 + (γ c 1) ^ 2) + 1) * (1 - q 2) ^ 2 := by ring
          rw [h1, mul_pow, sq_abs]
          have hbound : 4 * ((γ c 0) ^ 2 + (γ c 1) ^ 2) + 1 ≤ (2 * M + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
        have h0 : 0 ≤ (2 * M + 1) * |1 - q 2| := by positivity
        nlinarith [norm_nonneg (mkR3 (((2 * (1 - q 2)) • γ c) 0) (((2 * (1 - q 2)) • γ c) 1)
          (1 / 2 - q 2) - mkR3 0 0 (-(1 / 2)))]
    rw [dist_eq_norm]
    have hmul : (2 * M + 1) * |1 - q 2| < (2 * M + 1) * (ε / (4 * M + 2)) :=
      mul_lt_mul_of_pos_left hq2_dist (by positivity)
    have hhalf : (2 * M + 1) * (ε / (4 * M + 2)) = ε / 2 := by
      field_simp; ring
    linarith
  · -- Continuity away from the north pole (`xyComplex p ≠ 0`).
    have hopen : IsOpen {q : R3 | xyComplex q ≠ 0} :=
      isOpen_ne.preimage continuous_xyComplex
    have hcont_ne : ContinuousOn
        (fun q => let pt : ℝ² := (2 * (1 - q 2)) • γ (toCircle (Complex.I * wHat q))
          mkR3 (pt 0) (pt 1) (1 / 2 - q 2))
        {q : R3 | xyComplex q ≠ 0} := by
      have hc : ContinuousOn (fun q => toCircle (Complex.I * wHat q)) {q : R3 | xyComplex q ≠ 0} := by
        apply continuousOn_toCircle
        · exact continuousOn_const.mul (continuousOn_wHat fun _ h => h)
        · intro q hq; rw [norm_mul, Complex.norm_I, one_mul, norm_wHat hq]
      have hpt : ContinuousOn
          (fun q => (2 * (1 - q 2)) • γ (toCircle (Complex.I * wHat q)))
          {q : R3 | xyComplex q ≠ 0} :=
        (continuousOn_const.mul (continuousOn_const.sub (PiLp.continuous_apply 2 _ 2).continuousOn)).smul
          (hγ.comp_continuousOn hc)
      exact continuousOn_mkR3
        ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hpt)
        ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hpt)
        (continuousOn_const.sub (PiLp.continuous_apply 2 _ 2).continuousOn)
    have hca : ContinuousAt
        (fun q => let pt : ℝ² := (2 * (1 - q 2)) • γ (toCircle (Complex.I * wHat q))
          mkR3 (pt 0) (pt 1) (1 / 2 - q 2)) p :=
      hcont_ne.continuousAt (hopen.mem_nhds hw)
    have hca' : ContinuousAt (vaughanNorth γ) p := by
      refine hca.congr ?_
      filter_upwards [hopen.mem_nhds hw] with q hq
      simp [vaughanNorth, hq]
    exact hca'.continuousWithinAt

lemma continuousOn_vaughanH {γ : Circle → ℝ²} (hγ : Continuous γ) :
    ContinuousOn (vaughanH γ) (Metric.sphere (0 : R3) 1) := by
  let S_eq : Set R3 := {p | ‖p‖ = 1 ∧ |p 2| ≤ 1 / 2}
  let S_N : Set R3 := {p | ‖p‖ = 1 ∧ 1 / 2 ≤ p 2}
  let S_S : Set R3 := {p | ‖p‖ = 1 ∧ p 2 ≤ -(1 / 2)}
  have hcl_eq : IsClosed S_eq :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 2)) continuous_const)
  have hcl_N : IsClosed S_N :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2))
  have hcl_S : IsClosed S_S :=
    (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 2) continuous_const)
  have h_eq : ContinuousOn (vaughanH γ) S_eq := by
    refine (continuousOn_vaughanEq hγ).congr fun p ⟨_, hz⟩ => ?_
    rw [abs_le] at hz
    unfold vaughanH
    split_ifs <;> first | rfl | linarith
  have h_N : ContinuousOn (vaughanH γ) S_N := by
    refine (continuousOn_vaughanNorth hγ).congr fun p ⟨hp, hz⟩ => ?_
    unfold vaughanH
    split_ifs with h1 h2
    · rfl
    · linarith
    · have heq : p 2 = 1 / 2 := by linarith
      exact vaughanEq_eq_north_at_half γ
        (xyComplex_ne_zero_of_sphere hp (by rw [heq]; norm_num)) heq
  have h_S : ContinuousOn (vaughanH γ) S_S := by
    have hcomp : ContinuousOn (fun p : R3 => vaughanH γ (-p)) S_S :=
      h_N.comp continuous_neg.continuousOn fun p ⟨hp, hz⟩ =>
        ⟨by rw [norm_neg]; exact hp, by show 1 / 2 ≤ -p 2; linarith⟩
    exact hcomp.congr fun p ⟨hp, _⟩ => (vaughanH_neg γ hp).symm
  have hunion : ContinuousOn (vaughanH γ) ((S_eq ∪ S_N) ∪ S_S) :=
    (h_eq.union_of_isClosed h_N hcl_eq hcl_N).union_of_isClosed h_S (hcl_eq.union hcl_N) hcl_S
  refine hunion.mono fun p hp => ?_
  rw [mem_sphere_zero_iff_norm] at hp
  by_cases h1 : 1 / 2 ≤ p 2
  · exact Or.inl (Or.inr ⟨hp, h1⟩)
  · by_cases h2 : p 2 ≤ -(1 / 2)
    · exact Or.inr ⟨hp, h2⟩
    · exact Or.inl (Or.inl ⟨hp, abs_le.mpr ⟨by linarith, by linarith⟩⟩)

/-- Helper: if `γ` is injective and has no inscribed rectangle, equal midpoints and distances
force the unordered pairs `{u₁, v₁}` and `{u₂, v₂}` to coincide. -/
lemma no_rect_pair_eq {γ : Circle → ℝ²} (hγ_inj : Function.Injective γ)
    (hno : ∀ t₁ t₂ t₃ t₄ r, ¬ InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r)
    {u₁ v₁ u₂ v₂ : Circle}
    (hmid : (1 / 2 : ℝ) • (γ u₁ + γ v₁) = (1 / 2 : ℝ) • (γ u₂ + γ v₂))
    (hdist : dist (γ u₁) (γ v₁) = dist (γ u₂) (γ v₂)) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  have hsum : γ u₁ + γ v₁ = γ u₂ + γ v₂ := by
    have := congrArg ((2 : ℝ) • ·) hmid
    simp only [smul_smul] at this
    norm_num at this
    exact this
  by_contra h
  push Not at h
  have hab : γ u₁ ≠ γ u₂ := by
    intro h12
    have hu : u₁ = u₂ := hγ_inj h12
    have h34 : γ v₁ = γ v₂ := by
      have := hsum; rw [h12] at this; exact add_left_cancel this
    exact h.1 hu (hγ_inj h34)
  have hbc : γ u₂ ≠ γ v₁ := by
    intro h23
    have hv : v₁ = u₂ := hγ_inj h23.symm
    have h14 : γ u₁ = γ v₂ := by
      have := hsum; rw [h23] at this; rw [add_comm (γ v₁)] at this; exact add_right_cancel this
    exact h.2 (hγ_inj h14) hv
  exact hno u₁ u₂ v₁ v₂ (dist (γ u₁) (γ u₂) / dist (γ u₂) (γ v₁))
    ⟨hsum, hdist, hab, hbc, rfl⟩

/-- Helper: on the equatorial band `|z| ≤ 1/2`, equal ordered pairs `(eqU, eqV)` imply `p = ±q`. -/
lemma eqUV_inj_caseA {p q : R3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpz : |p 2| ≤ 1 / 2) (hqz : |q 2| ≤ 1 / 2)
    (hU : eqU p = eqU q) (hV : eqV p = eqV q) : p = q ∨ p = -q := by
  have hwp : xyComplex p ≠ 0 := xyComplex_ne_zero_of_sphere hp (by linarith)
  have hwq : xyComplex q ≠ 0 := xyComplex_ne_zero_of_sphere hq (by linarith)
  have hUc : wHat p * Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)) =
      wHat q * Complex.exp (Complex.I * (Real.pi * q 2 : ℝ)) := by
    rw [← eqU_coe hwp, ← eqU_coe hwq, hU]
  have hVc : -wHat p * Complex.exp (Complex.I * (-(Real.pi * p 2) : ℝ)) =
      -wHat q * Complex.exp (Complex.I * (-(Real.pi * q 2) : ℝ)) := by
    rw [← eqV_coe hwp, ← eqV_coe hwq, hV]
  have hprod : (wHat p) ^ 2 = (wHat q) ^ 2 := by
    have hm := congrArg₂ (· * ·) hUc hVc
    have h1 : (wHat p * Complex.exp (Complex.I * (Real.pi * p 2 : ℝ))) *
        (-wHat p * Complex.exp (Complex.I * (-(Real.pi * p 2) : ℝ))) = -(wHat p) ^ 2 := by
      have hexp : Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)) *
          Complex.exp (Complex.I * (-(Real.pi * p 2) : ℝ)) = 1 := by
        rw [← Complex.exp_add]; push_cast; simp [mul_neg]
      calc _ = -(wHat p) ^ 2 * (Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)) *
            Complex.exp (Complex.I * (-(Real.pi * p 2) : ℝ))) := by ring
        _ = -(wHat p) ^ 2 := by rw [hexp, mul_one]
    have h2 : (wHat q * Complex.exp (Complex.I * (Real.pi * q 2 : ℝ))) *
        (-wHat q * Complex.exp (Complex.I * (-(Real.pi * q 2) : ℝ))) = -(wHat q) ^ 2 := by
      have hexp : Complex.exp (Complex.I * (Real.pi * q 2 : ℝ)) *
          Complex.exp (Complex.I * (-(Real.pi * q 2) : ℝ)) = 1 := by
        rw [← Complex.exp_add]; push_cast; simp [mul_neg]
      calc _ = -(wHat q) ^ 2 * (Complex.exp (Complex.I * (Real.pi * q 2 : ℝ)) *
            Complex.exp (Complex.I * (-(Real.pi * q 2) : ℝ))) := by ring
        _ = -(wHat q) ^ 2 := by rw [hexp, mul_one]
    rw [h1, h2] at hm
    exact neg_inj.mp hm
  have hwne : wHat q ≠ 0 := by
    intro h0; have := norm_wHat hwq; simp [h0] at this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod with hw_eq | hw_neg
  · rw [hw_eq] at hUc
    have hexp : Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)) =
        Complex.exp (Complex.I * (Real.pi * q 2 : ℝ)) := mul_left_cancel₀ hwne hUc
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨n, hn⟩ := hexp
    have him := congrArg Complex.im hn
    simp [Complex.add_im, Complex.mul_im] at him
    have hpq_diff : p 2 - q 2 = 2 * (n : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have : Real.pi * (p 2 - q 2 - 2 * (n : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hpi
      · linarith
    have hn0 : n = 0 := by
      rw [abs_le] at hpz hqz
      have hn_lt : (n : ℝ) < 1 := by linarith
      have hn_gt : (-1 : ℝ) < (n : ℝ) := by linarith
      have : (n : ℤ) < 1 := by exact_mod_cast hn_lt
      have : (-1 : ℤ) < (n : ℤ) := by exact_mod_cast hn_gt
      omega
    have hz_eq : p 2 = q 2 := by rw [hn0] at hpq_diff; push_cast at hpq_diff; linarith
    have hnorm_xy : ‖xyComplex p‖ = ‖xyComplex q‖ := by
      have hsq : ‖xyComplex p‖ ^ 2 = ‖xyComplex q‖ ^ 2 := by
        have h1 := norm_xyComplex_sq p; have h2 := norm_xyComplex_sq q
        have h3 := r3_norm_sq p; have h4 := r3_norm_sq q
        rw [hp] at h3; rw [hq] at h4; rw [hz_eq] at h3
        linarith
      nlinarith [norm_nonneg (xyComplex p), norm_nonneg (xyComplex q)]
    have hxy : xyComplex p = xyComplex q := by
      have := congrArg (· * (‖xyComplex p‖ : ℂ)) hw_eq
      simp only [wHat, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwp))] at this
      rw [hnorm_xy, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwq))] at this
      exact this
    left
    exact r3_ext (congrArg Complex.re hxy) (congrArg Complex.im hxy) hz_eq
  · rw [hw_neg] at hUc
    have hexp : Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)) =
        -Complex.exp (Complex.I * (Real.pi * q 2 : ℝ)) := by
      apply mul_left_cancel₀ hwne
      calc wHat q * Complex.exp (Complex.I * (Real.pi * p 2 : ℝ))
          = -(-wHat q * Complex.exp (Complex.I * (Real.pi * p 2 : ℝ))) := by ring
        _ = -(wHat q * Complex.exp (Complex.I * (Real.pi * q 2 : ℝ))) := by rw [hUc]
        _ = wHat q * -Complex.exp (Complex.I * (Real.pi * q 2 : ℝ)) := by ring
    have hexp' : Complex.exp (Complex.I * (Real.pi * p 2 : ℝ)) =
        Complex.exp (Complex.I * (Real.pi * q 2 : ℝ) + Real.pi * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I]; linear_combination hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp'
    obtain ⟨n, hn⟩ := hexp'
    have him := congrArg Complex.im hn
    simp [Complex.add_im, Complex.mul_im] at him
    have hpq_diff : p 2 - q 2 = 2 * (n : ℝ) + 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have : Real.pi * (p 2 - q 2 - (2 * (n : ℝ) + 1)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hpi
      · linarith
    rw [abs_le] at hpz hqz
    have hn_le : (n : ℤ) ≤ 0 := by
      have : (n : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have hn_ge : (-1 : ℤ) ≤ (n : ℤ) := by
      have : (-1 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hz_neg : p 2 = -q 2 := by
      have hcases : n = 0 ∨ n = -1 := by omega
      rcases hcases with rfl | rfl <;> push_cast at hpq_diff <;> linarith
    have hnorm_xy : ‖xyComplex p‖ = ‖xyComplex q‖ := by
      have hsq : ‖xyComplex p‖ ^ 2 = ‖xyComplex q‖ ^ 2 := by
        have h1 := norm_xyComplex_sq p; have h2 := norm_xyComplex_sq q
        have h3 := r3_norm_sq p; have h4 := r3_norm_sq q
        rw [hp] at h3; rw [hq] at h4; rw [hz_neg, neg_sq] at h3
        linarith
      nlinarith [norm_nonneg (xyComplex p), norm_nonneg (xyComplex q)]
    have hxy : xyComplex p = -xyComplex q := by
      have := congrArg (· * (‖xyComplex p‖ : ℂ)) hw_neg
      simp only [wHat, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwp)),
        neg_mul] at this
      rw [hnorm_xy, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwq))] at this
      exact this
    right
    exact r3_ext (congrArg Complex.re hxy) (congrArg Complex.im hxy) hz_neg

/-- Helper: injectivity on the upper hemisphere `p 2 ≥ 0, q 2 ≥ 0`. -/
lemma vaughanH_inj_nonneg {γ : Circle → ℝ²} (hγ_inj : Function.Injective γ)
    (hno : ∀ t₁ t₂ t₃ t₄ r, ¬ InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r)
    {p q : R3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hp0 : 0 ≤ p 2) (hq0 : 0 ≤ q 2)
    (heq : vaughanH γ p = vaughanH γ q) : p = q ∨ p = -q := by
  have hz3 := congrArg (fun v : R3 => v 2) heq
  by_cases hp_gt : p 2 > 1 / 2
  · have hp_val : vaughanH γ p = vaughanNorth γ p := by unfold vaughanH; rw [if_pos hp_gt]
    have hp3 : (vaughanH γ p) 2 = 1 / 2 - p 2 := by
      rw [hp_val]; unfold vaughanNorth; split_ifs <;> rfl
    have hq_gt : q 2 > 1 / 2 := by
      by_contra hq_le
      have hq_nlt : ¬ (q 2 < -(1 / 2)) := by linarith
      have hq_val : vaughanH γ q = vaughanEq γ q := by
        unfold vaughanH; rw [if_neg hq_le, if_neg hq_nlt]
      have hq3 : (vaughanH γ q) 2 = dist (γ (eqU q)) (γ (eqV q)) := by rw [hq_val]; rfl
      have hdist_nonneg : 0 ≤ dist (γ (eqU q)) (γ (eqV q)) := dist_nonneg
      linarith
    have hq_val : vaughanH γ q = vaughanNorth γ q := by unfold vaughanH; rw [if_pos hq_gt]
    have hq3 : (vaughanH γ q) 2 = 1 / 2 - q 2 := by
      rw [hq_val]; unfold vaughanNorth; split_ifs <;> rfl
    have hz_eq : p 2 = q 2 := by linarith
    by_cases hwp : xyComplex p = 0
    · have hp1 : p 2 = 1 := by
        have h0 : ‖xyComplex p‖ ^ 2 = 0 := by simp [hwp]
        rw [norm_xyComplex_sq] at h0
        have hsq := r3_norm_sq p; rw [hp] at hsq; nlinarith
      have hwq : xyComplex q = 0 := by
        have hsq := r3_norm_sq q; rw [hq, ← hz_eq, hp1] at hsq
        have h0 : ‖xyComplex q‖ ^ 2 = 0 := by rw [norm_xyComplex_sq]; nlinarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      have hp0' : p 0 = 0 := congrArg Complex.re hwp
      have hp1' : p 1 = 0 := congrArg Complex.im hwp
      have hq0' : q 0 = 0 := congrArg Complex.re hwq
      have hq1' : q 1 = 0 := congrArg Complex.im hwq
      left
      exact r3_ext (by linarith) (by linarith) hz_eq
    · have hp_lt1 : p 2 < 1 := by
        have hpos : 0 < ‖xyComplex p‖ ^ 2 := by positivity
        rw [norm_xyComplex_sq] at hpos
        have hsq := r3_norm_sq p; rw [hp] at hsq; nlinarith
      have hwq : xyComplex q ≠ 0 :=
        xyComplex_ne_zero_of_sphere hq (by rw [← hz_eq, abs_of_nonneg hp0]; exact hp_lt1)
      rw [hp_val, hq_val] at heq
      simp only [vaughanNorth, hwp, hwq, ↓reduceIte] at heq
      have h0 := congrArg (fun v : R3 => v 0) heq
      have h1 := congrArg (fun v : R3 => v 1) heq
      simp only [mkR3_0, mkR3_1, PiLp.smul_apply, smul_eq_mul, hz_eq] at h0 h1
      have hfac : 2 * (1 - q 2) ≠ 0 := by linarith
      have hγ_eq : γ (toCircle (Complex.I * wHat p)) = γ (toCircle (Complex.I * wHat q)) := by
        ext i; fin_cases i
        · exact mul_left_cancel₀ hfac h0
        · exact mul_left_cancel₀ hfac h1
      have hc_eq := hγ_inj hγ_eq
      have hI_eq : Complex.I * wHat p = Complex.I * wHat q := by
        have hp_n : ‖Complex.I * wHat p‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, norm_wHat hwp]
        have hq_n : ‖Complex.I * wHat q‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, norm_wHat hwq]
        rw [← toCircle_coe hp_n, ← toCircle_coe hq_n, hc_eq]
      have hw_eq : wHat p = wHat q := mul_left_cancel₀ Complex.I_ne_zero hI_eq
      have hnorm_xy : ‖xyComplex p‖ = ‖xyComplex q‖ := by
        have hsq : ‖xyComplex p‖ ^ 2 = ‖xyComplex q‖ ^ 2 := by
          have h1' := norm_xyComplex_sq p; have h2' := norm_xyComplex_sq q
          have h3' := r3_norm_sq p; have h4' := r3_norm_sq q
          rw [hp] at h3'; rw [hq] at h4'; rw [hz_eq] at h3'
          linarith
        nlinarith [norm_nonneg (xyComplex p), norm_nonneg (xyComplex q)]
      have hxy : xyComplex p = xyComplex q := by
        have := congrArg (· * (‖xyComplex p‖ : ℂ)) hw_eq
        simp only [wHat, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwp))] at this
        rw [hnorm_xy, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hwq))] at this
        exact this
      left
      exact r3_ext (congrArg Complex.re hxy) (congrArg Complex.im hxy) hz_eq
  · have hp_nlt : ¬ (p 2 < -(1 / 2)) := by linarith
    have hp_val : vaughanH γ p = vaughanEq γ p := by
      unfold vaughanH; rw [if_neg hp_gt, if_neg hp_nlt]
    have hq_le : ¬ (q 2 > 1 / 2) := by
      intro hq_gt
      have hp3 : (vaughanH γ p) 2 = dist (γ (eqU p)) (γ (eqV p)) := by rw [hp_val]; rfl
      have hq_val : vaughanH γ q = vaughanNorth γ q := by unfold vaughanH; rw [if_pos hq_gt]
      have hq3 : (vaughanH γ q) 2 = 1 / 2 - q 2 := by
        rw [hq_val]; unfold vaughanNorth; split_ifs <;> rfl
      have hdist_nonneg : 0 ≤ dist (γ (eqU p)) (γ (eqV p)) := dist_nonneg
      linarith
    have hq_nlt : ¬ (q 2 < -(1 / 2)) := by linarith
    have hq_val : vaughanH γ q = vaughanEq γ q := by
      unfold vaughanH; rw [if_neg hq_le, if_neg hq_nlt]
    rw [hp_val, hq_val] at heq
    have hmid : (1 / 2 : ℝ) • (γ (eqU p) + γ (eqV p)) = (1 / 2 : ℝ) • (γ (eqU q) + γ (eqV q)) := by
      ext i; fin_cases i
      · exact congrArg (fun v : R3 => v 0) heq
      · exact congrArg (fun v : R3 => v 1) heq
    have hdist : dist (γ (eqU p)) (γ (eqV p)) = dist (γ (eqU q)) (γ (eqV q)) :=
      congrArg (fun v : R3 => v 2) heq
    have hpz : |p 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hqz : |q 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rcases no_rect_pair_eq hγ_inj hno hmid hdist with ⟨hU, hV⟩ | ⟨hU, hV⟩
    · exact eqUV_inj_caseA hp hq hpz hqz hU hV
    · have hwq : xyComplex q ≠ 0 := xyComplex_ne_zero_of_sphere hq (by linarith)
      have hqz' : |(-q) 2| ≤ 1 / 2 := by
        show |-(q 2)| ≤ 1 / 2; rwa [abs_neg]
      have hres := eqUV_inj_caseA hp (by rw [norm_neg]; exact hq) hpz hqz'
        (by rw [eqU_neg hwq]; exact hU) (by rw [eqV_neg hwq]; exact hV)
      rcases hres with h | h
      · exact Or.inr h
      · rw [neg_neg] at h; exact Or.inl h

/-- Injectivity of `vaughanH γ` modulo antipodes, assuming `γ` is injective and admits no
inscribed rectangle. -/
lemma vaughanH_injective_mod_neg {γ : Circle → ℝ²} (hγ_inj : Function.Injective γ)
    (hno : ∀ t₁ t₂ t₃ t₄ r, ¬ InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r)
    {p q : R3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (heq : vaughanH γ p = vaughanH γ q) :
    p = q ∨ p = -q := by
  by_cases hp0 : 0 ≤ p 2 <;> by_cases hq0 : 0 ≤ q 2
  · exact vaughanH_inj_nonneg hγ_inj hno hp hq hp0 hq0 heq
  · have := vaughanH_inj_nonneg hγ_inj hno hp (by rw [norm_neg]; exact hq) hp0
      (by show 0 ≤ -q 2; linarith) (by rw [vaughanH_neg γ hq]; exact heq)
    rcases this with h | h
    · exact Or.inr h
    · rw [neg_neg] at h; exact Or.inl h
  · have := vaughanH_inj_nonneg hγ_inj hno (by rw [norm_neg]; exact hp) hq
      (by show 0 ≤ -p 2; linarith) hq0 (by rw [vaughanH_neg γ hp]; exact heq)
    rcases this with h | h
    · exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · exact Or.inl (neg_inj.mp h)
  · have := vaughanH_inj_nonneg hγ_inj hno (by rw [norm_neg]; exact hp) (by rw [norm_neg]; exact hq)
      (by show 0 ≤ -p 2; linarith) (by show 0 ≤ -q 2; linarith)
      (by rw [vaughanH_neg γ hp, vaughanH_neg γ hq]; exact heq)
    rcases this with h | h
    · exact Or.inl (neg_inj.mp h)
    · rw [neg_neg] at h; exact Or.inr (neg_eq_iff_eq_neg.mp h)

/-- The orthogonal frame `u(q) = q i q⁻¹` and `v(q) = q j q⁻¹` on unit quaternions. -/
def frameU (q : Quat) : R3 :=
  mkR3
    (q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2)
    (2 * (q 1 * q 2 + q 0 * q 3))
    (2 * (q 1 * q 3 - q 0 * q 2))

def frameV (q : Quat) : R3 :=
  mkR3
    (2 * (q 1 * q 2 - q 0 * q 3))
    (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2)
    (2 * (q 2 * q 3 + q 0 * q 1))

lemma continuous_frameU : Continuous frameU := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  apply continuous_pi
  intro i; fin_cases i <;>
    exact by
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fun_prop

lemma continuous_frameV : Continuous frameV := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  apply continuous_pi
  intro i; fin_cases i <;>
    exact by
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fun_prop

lemma frameU_norm {q : Quat} (hq : ‖q‖ = 1) : ‖frameU q‖ = 1 := by
  have hqsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by rw [← quat_norm_sq, hq]; norm_num
  have hsq : ‖frameU q‖ ^ 2 = 1 := by
    rw [r3_norm_sq]; simp only [frameU, mkR3_0, mkR3_1, mkR3_2]
    nlinarith [hqsq]
  nlinarith [norm_nonneg (frameU q)]

lemma frameV_norm {q : Quat} (hq : ‖q‖ = 1) : ‖frameV q‖ = 1 := by
  have hqsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by rw [← quat_norm_sq, hq]; norm_num
  have hsq : ‖frameV q‖ ^ 2 = 1 := by
    rw [r3_norm_sq]; simp only [frameV, mkR3_0, mkR3_1, mkR3_2]
    nlinarith [hqsq]
  nlinarith [norm_nonneg (frameV q)]

lemma frameU_ne_pm_frameV {q : Quat} (hq : ‖q‖ = 1) :
    frameU q ≠ frameV q ∧ frameU q ≠ -frameV q := by
  have hdot : frameU q 0 * frameV q 0 + frameU q 1 * frameV q 1 + frameU q 2 * frameV q 2 = 0 := by
    simp only [frameU, frameV, mkR3_0, mkR3_1, mkR3_2]; ring
  have hnorm : frameU q 0 ^ 2 + frameU q 1 ^ 2 + frameU q 2 ^ 2 = 1 := by
    rw [← r3_norm_sq, frameU_norm hq]; norm_num
  constructor
  · intro h
    rw [h] at hdot hnorm
    linarith
  · intro h
    have h0 : frameV q 0 = -frameU q 0 := by
      have := congrArg (fun v : R3 => v 0) h; simp at this; linarith
    have h1 : frameV q 1 = -frameU q 1 := by
      have := congrArg (fun v : R3 => v 1) h; simp at this; linarith
    have h2 : frameV q 2 = -frameU q 2 := by
      have := congrArg (fun v : R3 => v 2) h; simp at this; linarith
    rw [h0, h1, h2] at hdot
    linarith

lemma frameU_mul_genI (q : Quat) : frameU (qmul q Q16.genI.toQuat) = frameU q := by
  rw [Q16.genI_toQuat]
  apply r3_ext <;> simp only [frameU, qmul, mkQ_0, mkQ_1, mkQ_2, mkQ_3, mkR3_0, mkR3_1, mkR3_2] <;> ring

lemma frameV_mul_genI (q : Quat) : frameV (qmul q Q16.genI.toQuat) = -frameV q := by
  rw [Q16.genI_toQuat]
  apply r3_ext <;> simp only [frameV, qmul, mkQ_0, mkQ_1, mkQ_2, mkQ_3, PiLp.neg_apply,
    mkR3_0, mkR3_1, mkR3_2] <;> ring

lemma frameU_mul_genR (q : Quat) : frameU (qmul q Q16.genR.toQuat) = frameV q := by
  rw [Q16.genR_toQuat]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply r3_ext <;>
    (simp only [frameU, frameV, qmul, mkQ_0, mkQ_1, mkQ_2, mkQ_3, mkR3_0, mkR3_1, mkR3_2]
     ring_nf; rw [hs2]; ring)

lemma frameV_mul_genR (q : Quat) : frameV (qmul q Q16.genR.toQuat) = frameU q := by
  rw [Q16.genR_toQuat]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply r3_ext <;>
    (simp only [frameU, frameV, qmul, mkQ_0, mkQ_1, mkQ_2, mkQ_3, mkR3_0, mkR3_1, mkR3_2]
     ring_nf; rw [hs2]; ring)

/-- The `Q₁₆`-equivariant map `S³ → S²` obtained from Vaughan's embedding. -/
def mapF (γ : Circle → ℝ²) (q : Quat) : R3 :=
  let d := vaughanH γ (frameU q) - vaughanH γ (frameV q)
  ‖d‖⁻¹ • d

lemma mapF_norm {γ : Circle → ℝ²} (hγ_inj : Function.Injective γ)
    (hno : ∀ t₁ t₂ t₃ t₄ r, ¬ InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r)
    {q : Quat} (hq : ‖q‖ = 1) : ‖mapF γ q‖ = 1 := by
  have hne : vaughanH γ (frameU q) - vaughanH γ (frameV q) ≠ 0 := by
    intro h0
    have heq := sub_eq_zero.mp h0
    have hpm := vaughanH_injective_mod_neg hγ_inj hno (frameU_norm hq) (frameV_norm hq) heq
    have hne' := frameU_ne_pm_frameV hq
    rcases hpm with h | h
    · exact hne'.1 h
    · exact hne'.2 h
  simp only [mapF, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)

lemma continuousOn_mapF {γ : Circle → ℝ²} (hγ : Continuous γ) (hγ_inj : Function.Injective γ)
    (hno : ∀ t₁ t₂ t₃ t₄ r, ¬ InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r) :
    ContinuousOn (mapF γ) (Metric.sphere (0 : Quat) 1) := by
  have hd : ContinuousOn (fun q => vaughanH γ (frameU q) - vaughanH γ (frameV q))
      (Metric.sphere (0 : Quat) 1) := by
    refine ((continuousOn_vaughanH hγ).comp continuous_frameU.continuousOn fun q hq => ?_).sub
      ((continuousOn_vaughanH hγ).comp continuous_frameV.continuousOn fun q hq => ?_)
    · rw [mem_sphere_zero_iff_norm] at hq ⊢; exact frameU_norm hq
    · rw [mem_sphere_zero_iff_norm] at hq ⊢; exact frameV_norm hq
  refine (hd.norm.inv₀ fun q hq => ?_).smul hd
  rw [mem_sphere_zero_iff_norm] at hq
  apply norm_ne_zero_iff.mpr
  intro h0
  have heq := sub_eq_zero.mp h0
  have hpm := vaughanH_injective_mod_neg hγ_inj hno (frameU_norm hq) (frameV_norm hq) heq
  have hne' := frameU_ne_pm_frameV hq
  rcases hpm with h | h
  · exact hne'.1 h
  · exact hne'.2 h

lemma mapF_mul_genI (γ : Circle → ℝ²) {q : Quat} (hq : ‖q‖ = 1) :
    mapF γ (qmul q Q16.genI.toQuat) = mapF γ q := by
  simp only [mapF, frameU_mul_genI, frameV_mul_genI, vaughanH_neg γ (frameV_norm hq)]

lemma mapF_mul_genR (γ : Circle → ℝ²) (q : Quat) :
    mapF γ (qmul q Q16.genR.toQuat) = -mapF γ q := by
  simp only [mapF, frameU_mul_genR, frameV_mul_genR]
  have h1 : vaughanH γ (frameV q) - vaughanH γ (frameU q) =
      -(vaughanH γ (frameU q) - vaughanH γ (frameV q)) := by abel
  rw [h1, norm_neg, smul_neg]

lemma mapF_mul_Q16 (γ : Circle → ℝ²) :
    ∀ g : Q16, ∀ q : Quat, ‖q‖ = 1 →
      mapF γ (qmul q g.toQuat) = if g.chi = 0 then mapF γ q else -mapF γ q := by
  apply Q16.induction_gen
  · intro q _
    rw [qmul_one, Q16.chi_one]; simp
  · intro g ih q hq
    rw [Q16.toQuat_mul, ← qmul_assoc]
    have hqg : ‖qmul q g.toQuat‖ = 1 := by rw [qmul_norm, hq, Q16.toQuat_norm, mul_one]
    rw [mapF_mul_genI γ hqg, ih q hq, Q16.chi_mul]
    have hchiI : Q16.genI.chi = 0 := by decide
    rw [hchiI, add_zero]
  · intro g ih q hq
    rw [Q16.toQuat_mul, ← qmul_assoc, mapF_mul_genR, ih q hq, Q16.chi_mul]
    have hchiR : Q16.genR.chi = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hcases : g.chi = 0 ∨ g.chi = 1 := (show ∀ x : Q16, x.chi = 0 ∨ x.chi = 1 by decide) g
    rw [hchiR]
    rcases hcases with h | h <;> simp [h, h11]

/-- Discrete 3-coloring `colorOf : R3 → Fin 3` selecting the first coordinate of largest
absolute value. -/
def colorOf (v : R3) : Fin 3 :=
  if |v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0| then 0
  else if |v 2| ≤ |v 1| then 1
  else 2

/-- Sign `signOf : R3 → ZMod 2` of the selected coordinate. -/
def signOf (v : R3) : ZMod 2 :=
  if 0 ≤ v (colorOf v) then 0 else 1

lemma colorOf_neg (v : R3) : colorOf (-v) = colorOf v := by
  simp [colorOf]

lemma abs_apply_colorOf_gt_half {v : R3} (hv : ‖v‖ = 1) :
    (1 / 2 : ℝ) < |v (colorOf v)| := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← r3_norm_sq, hv]; norm_num
  have hle : |v 0| ≤ |v (colorOf v)| ∧ |v 1| ≤ |v (colorOf v)| ∧ |v 2| ≤ |v (colorOf v)| := by
    by_cases h1 : |v 1| ≤ |v 0| ∧ |v 2| ≤ |v 0|
    · rw [colorOf, if_pos h1]
      exact ⟨le_rfl, h1.1, h1.2⟩
    · by_cases h2 : |v 2| ≤ |v 1|
      · rw [colorOf, if_neg h1, if_pos h2]
        push Not at h1
        refine ⟨?_, le_rfl, h2⟩
        by_contra hlt; push Not at hlt
        exact absurd (le_trans h2 (le_of_lt hlt)) (not_le.mpr (h1 (le_of_lt hlt)))
      · rw [colorOf, if_neg h1, if_neg h2]
        push Not at h1 h2
        refine ⟨?_, le_of_lt h2, le_rfl⟩
        by_contra hlt; push Not at hlt
        by_cases h10 : |v 1| ≤ |v 0|
        · exact absurd (le_of_lt hlt) (not_le.mpr (h1 h10))
        · push Not at h10; linarith
  have h0 : v 0 ^ 2 ≤ |v (colorOf v)| ^ 2 := by
    rw [← sq_abs (v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hle.1 2
  have h1 : v 1 ^ 2 ≤ |v (colorOf v)| ^ 2 := by
    rw [← sq_abs (v 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hle.2.1 2
  have h2 : v 2 ^ 2 ≤ |v (colorOf v)| ^ 2 := by
    rw [← sq_abs (v 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hle.2.2 2
  nlinarith [abs_nonneg (v (colorOf v))]

lemma signOf_neg {v : R3} (hv : ‖v‖ = 1) : signOf (-v) = signOf v + 1 := by
  have hgt := abs_apply_colorOf_gt_half hv
  have hne : v (colorOf v) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hgt; linarith
  simp only [signOf, colorOf_neg, PiLp.neg_apply]
  split_ifs with h1 h2
  · exfalso; exact hne (le_antisymm (by linarith) h2)
  · decide
  · decide
  · exfalso; linarith

lemma norm_sub_gt_one_of_signOf_ne {v w : R3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hc : colorOf v = colorOf w) (hs : signOf v ≠ signOf w) :
    1 < ‖v - w‖ := by
  have hgv := abs_apply_colorOf_gt_half hv
  have hgw := abs_apply_colorOf_gt_half hw
  rw [← hc] at hgw
  have hle : |v (colorOf v) - w (colorOf v)| ≤ ‖v - w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - w) (colorOf v)
  simp only [signOf, ← hc] at hs
  by_cases h1 : 0 ≤ v (colorOf v) <;> by_cases h2 : 0 ≤ w (colorOf v)
  · simp [h1, h2] at hs
  · have hv1 : (1 / 2 : ℝ) < v (colorOf v) := by rwa [abs_of_nonneg h1] at hgv
    have hw1 : w (colorOf v) < -(1 / 2 : ℝ) := by
      rw [abs_of_neg (not_le.mp h2)] at hgw; linarith
    have habs : 1 < |v (colorOf v) - w (colorOf v)| := by
      rw [abs_of_pos (by linarith)]; linarith
    linarith
  · have hv1 : v (colorOf v) < -(1 / 2 : ℝ) := by
      rw [abs_of_neg (not_le.mp h1)] at hgv; linarith
    have hw1 : (1 / 2 : ℝ) < w (colorOf v) := by rwa [abs_of_nonneg h2] at hgw
    have habs : 1 < |v (colorOf v) - w (colorOf v)| := by
      rw [abs_of_neg (by linarith)]; linarith
    linarith
  · simp [h1, h2] at hs

/-- From a Jordan curve with no inscribed rectangle, we obtain a `Q₁₆`-invariant 3-coloring `k`,
a `χ`-equivariant sign `s`, and a separation scale `δ > 0` on `S³`. -/
lemma exists_color_sign_on_S3 {γ : Circle → ℝ²} (hγ : Topology.IsEmbedding γ)
    (hno : ∀ t₁ t₂ t₃ t₄ r, ¬ InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r) :
    ∃ (k : Quat → Fin 3) (s : Quat → ZMod 2) (δ : ℝ), 0 < δ ∧
      (∀ q, ‖q‖ = 1 → ∀ g : Q16, k (qmul q g.toQuat) = k q) ∧
      (∀ q, ‖q‖ = 1 → ∀ g : Q16, s (qmul q g.toQuat) = s q + g.chi) ∧
      (∀ q₁ q₂, ‖q₁‖ = 1 → ‖q₂‖ = 1 → ‖q₁ - q₂‖ < δ → k q₁ = k q₂ → s q₁ = s q₂) := by
  have hunif : UniformContinuousOn (mapF γ) (Metric.sphere (0 : Quat) 1) :=
    (isCompact_sphere (0 : Quat) 1).uniformContinuousOn_of_continuous
      (continuousOn_mapF hγ.continuous hγ.injective hno)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif 1 zero_lt_one
  refine ⟨fun q => colorOf (mapF γ q), fun q => signOf (mapF γ q), δ, hδpos, ?_, ?_, ?_⟩
  · intro q hq g
    dsimp only
    rw [mapF_mul_Q16 γ g q hq]
    split_ifs <;> simp [colorOf_neg]
  · intro q hq g
    dsimp only
    rw [mapF_mul_Q16 γ g q hq]
    have hfn : ‖mapF γ q‖ = 1 := mapF_norm hγ.injective hno hq
    have hcases : g.chi = 0 ∨ g.chi = 1 := (show ∀ x : Q16, x.chi = 0 ∨ x.chi = 1 by decide) g
    rcases hcases with h | h <;> simp [h, signOf_neg hfn]
  · intro q₁ q₂ hq₁ hq₂ hdist hkeq
    dsimp only at hkeq ⊢
    by_contra hne
    have hgt : 1 < ‖mapF γ q₁ - mapF γ q₂‖ :=
      norm_sub_gt_one_of_signOf_ne (mapF_norm hγ.injective hno hq₁)
        (mapF_norm hγ.injective hno hq₂) hkeq hne
    have hlt : dist (mapF γ q₁) (mapF γ q₂) < 1 :=
      hδ q₁ (mem_sphere_zero_iff_norm.mpr hq₁) q₂ (mem_sphere_zero_iff_norm.mpr hq₂)
        (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at hlt
    linarith

/- ### Section 3: Abstract `GComplex`, `mod2Inv`, and Theorems A, B, C -/

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by revert a; decide

lemma zmod2_eq_iff (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide

lemma zmod2_even_nsmul {n : ℕ} (hn : Even n) (x : ZMod 2) : (n : ZMod 2) * x = 0 := by
  obtain ⟨k, rfl⟩ := hn
  push_cast
  rw [zmod2_add_self, zero_mul]

/-- The 2-cochain primitive `η(a, b, c)` witnessing `(ω')³ + ω³ = δ η` over `ZMod 2`. -/
def etaVal (s0 s1 s2 s0' s1' s2' : ZMod 2) : ZMod 2 :=
  (s0' + s1') * (s1' + s2') * (s2 + s2') +
  (s0' + s1') * (s1 + s1') * (s1 + s2) +
  (s0 + s0') * (s0 + s1) * (s1 + s2)

lemma etaVal_shift (s0 s1 s2 s0' s1' s2' c : ZMod 2) :
    etaVal (s0 + c) (s1 + c) (s2 + c) (s0' + c) (s1' + c) (s2' + c) =
    etaVal s0 s1 s2 s0' s1' s2' := by
  revert s0 s1 s2 s0' s1' s2' c; decide

lemma zmod2_cube_diff (s0 s1 s2 s3 s0' s1' s2' s3' : ZMod 2) :
    (s0' + s1') * (s1' + s2') * (s2' + s3') + (s0 + s1) * (s1 + s2) * (s2 + s3) =
    etaVal s1 s2 s3 s1' s2' s3' + etaVal s0 s2 s3 s0' s2' s3' +
    etaVal s0 s1 s3 s0' s1' s3' + etaVal s0 s1 s2 s0' s1' s2' := by
  revert s0 s1 s2 s3 s0' s1' s2' s3'; decide

lemma zmod2_swap_pos01 (a b c d : ZMod 2) :
    (a + b) * (b + c) * (c + d) + (b + a) * (a + c) * (c + d) = (a + b) * (c + d) := by
  revert a b c d; decide

lemma zmod2_swap_pos12 (a b c d : ZMod 2) :
    (c + a) * (a + b) * (b + d) + (c + b) * (b + a) * (a + d) = (a + b) * (c + d) := by
  revert a b c d; decide

lemma zmod2_swap_pos23 (a b c d : ZMod 2) :
    (c + d) * (d + a) * (a + b) + (c + d) * (d + b) * (b + a) = (a + b) * (c + d) := by
  revert a b c d; decide

/-- Right `Q₁₆`-action lifted to finite sets of vertices. -/
def actSet {V : Type*} [DecidableEq V] (act : V → Q16 → V) (s : Finset V) (g : Q16) : Finset V :=
  s.image (fun v => act v g)

lemma act_inj {V : Type*} (act : V → Q16 → V) (h1 : ∀ v, act v 1 = v)
    (hmul : ∀ v g h, act (act v g) h = act v (g * h)) (g : Q16) :
    Function.Injective (fun v => act v g) := by
  intro u v huv
  have h := congrArg (fun x => act x g⁻¹) huv
  rw [hmul, hmul, mul_inv_cancel, h1, h1] at h
  exact h

lemma actSet_one {V : Type*} [DecidableEq V] (act : V → Q16 → V) (h1 : ∀ v, act v 1 = v)
    (s : Finset V) : actSet act s 1 = s := by
  ext v; simp [actSet, h1]

lemma actSet_mul {V : Type*} [DecidableEq V] (act : V → Q16 → V)
    (hmul : ∀ v g h, act (act v g) h = act v (g * h)) (s : Finset V) (g h : Q16) :
    actSet act (actSet act s g) h = actSet act s (g * h) := by
  ext v; simp [actSet, hmul]

lemma actSet_card {V : Type*} [DecidableEq V] (act : V → Q16 → V) (h1 : ∀ v, act v 1 = v)
    (hmul : ∀ v g h, act (act v g) h = act v (g * h)) (s : Finset V) (g : Q16) :
    (actSet act s g).card = s.card :=
  Finset.card_image_of_injective s (act_inj act h1 hmul g)

lemma actSet_subset {V : Type*} [DecidableEq V] (act : V → Q16 → V) {s t : Finset V}
    (h : s ⊆ t) (g : Q16) : actSet act s g ⊆ actSet act t g :=
  Finset.image_subset_image h

lemma actSet_subset_iff {V : Type*} [DecidableEq V] (act : V → Q16 → V) (h1 : ∀ v, act v 1 = v)
    (hmul : ∀ v g h, act (act v g) h = act v (g * h)) {s t : Finset V} (g : Q16) :
    actSet act s g ⊆ actSet act t g ↔ s ⊆ t := by
  constructor
  · intro h
    have := actSet_subset act h g⁻¹
    rwa [actSet_mul act hmul, actSet_mul act hmul, mul_inv_cancel,
      actSet_one act h1, actSet_one act h1] at this
  · exact fun h => actSet_subset act h g

lemma actSet_sdiff {V : Type*} [DecidableEq V] (act : V → Q16 → V) (h1 : ∀ v, act v 1 = v)
    (hmul : ∀ v g h, act (act v g) h = act v (g * h)) (s t : Finset V) (g : Q16) :
    actSet act (s \ t) g = actSet act s g \ actSet act t g := by
  have hinj := act_inj act h1 hmul g
  ext v
  simp only [actSet, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨u, ⟨hus, hut⟩, rfl⟩
    refine ⟨⟨u, hus, rfl⟩, ?_⟩
    rintro ⟨w, hwt, hw⟩
    exact hut ((hinj hw) ▸ hwt)
  · rintro ⟨⟨u, hus, rfl⟩, hnt⟩
    exact ⟨u, ⟨hus, fun hut => hnt ⟨u, hut, rfl⟩⟩, rfl⟩

lemma actSet_nonempty {V : Type*} [DecidableEq V] (act : V → Q16 → V) {s : Finset V} (g : Q16) :
    (actSet act s g).Nonempty ↔ s.Nonempty :=
  Finset.image_nonempty

/-- Convex hull of the base tetrahedron `T_{m, n}` in the join `J = C₈ * C₈'`. -/
def InTetConv (m n : ZMod 8) (x : Quat) : Prop :=
  ∃ t0 t1 s0 s1 : ℝ, 0 ≤ t0 ∧ 0 ≤ t1 ∧ 0 ≤ s0 ∧ 0 ≤ s1 ∧ t0 + t1 + s0 + s1 = 1 ∧
    x = t0 • (⟨false, m⟩ : Q16).toQuat + t1 • (⟨false, m + 1⟩ : Q16).toQuat +
        s0 • (⟨true, n⟩ : Q16).toQuat + s1 • (⟨true, n + 1⟩ : Q16).toQuat

lemma InTetConv_barycenter {V : Type*} {m n : ZMod 8} {pos : V → Quat} {τ : Finset V}
    (hne : τ.Nonempty) (hτ : ∀ v ∈ τ, InTetConv m n (pos v)) :
    InTetConv m n ((τ.card : ℝ)⁻¹ • ∑ v ∈ τ, pos v) := by
  classical
  choose t0 t1 s0 s1 ht0 ht1 hs0 hs1 hsum hpos using fun v : τ => hτ v.1 v.2
  have hc : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcne : (τ.card : ℝ) ≠ 0 := ne_of_gt hc
  refine ⟨(τ.card : ℝ)⁻¹ * ∑ v ∈ τ.attach, t0 v, (τ.card : ℝ)⁻¹ * ∑ v ∈ τ.attach, t1 v,
    (τ.card : ℝ)⁻¹ * ∑ v ∈ τ.attach, s0 v, (τ.card : ℝ)⁻¹ * ∑ v ∈ τ.attach, s1 v,
    mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun v _ => ht0 v),
    mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun v _ => ht1 v),
    mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun v _ => hs0 v),
    mul_nonneg (inv_nonneg.mpr hc.le) (Finset.sum_nonneg fun v _ => hs1 v), ?_, ?_⟩
  · have htot : (∑ v ∈ τ.attach, t0 v) + (∑ v ∈ τ.attach, t1 v) +
        (∑ v ∈ τ.attach, s0 v) + (∑ v ∈ τ.attach, s1 v) = (τ.card : ℝ) := by
      simp only [← Finset.sum_add_distrib]
      trans ∑ _v ∈ τ.attach, (1 : ℝ)
      · exact Finset.sum_congr rfl fun v _ => hsum v
      · simp
    calc _ = (τ.card : ℝ)⁻¹ * ((∑ v ∈ τ.attach, t0 v) + (∑ v ∈ τ.attach, t1 v) +
          (∑ v ∈ τ.attach, s0 v) + (∑ v ∈ τ.attach, s1 v)) := by ring
      _ = (τ.card : ℝ)⁻¹ * (τ.card : ℝ) := by rw [htot]
      _ = 1 := inv_mul_cancel₀ hcne
  · have hsum_pos : ∑ v ∈ τ, pos v =
        (∑ v ∈ τ.attach, t0 v) • (⟨false, m⟩ : Q16).toQuat +
        (∑ v ∈ τ.attach, t1 v) • (⟨false, m + 1⟩ : Q16).toQuat +
        (∑ v ∈ τ.attach, s0 v) • (⟨true, n⟩ : Q16).toQuat +
        (∑ v ∈ τ.attach, s1 v) • (⟨true, n + 1⟩ : Q16).toQuat := by
      rw [← Finset.sum_attach τ pos]
      simp only [Finset.sum_smul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => hpos v
    rw [hsum_pos, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]

lemma InTetConv_norm_ge_half {m n : ZMod 8} {x : Quat} (hx : InTetConv m n x) :
    (1 / 2 : ℝ) ≤ ‖x‖ := by
  obtain ⟨t0, t1, s0, s1, ht0, ht1, hs0, hs1, hsum, rfl⟩ := hx
  have hcos_add : ∀ k : ZMod 8,
      Real.cos ((k.val : ℝ) * Real.pi / 4) * Real.cos (((k + 1 : ZMod 8).val : ℝ) * Real.pi / 4) +
      Real.sin ((k.val : ℝ) * Real.pi / 4) * Real.sin (((k + 1 : ZMod 8).val : ℝ) * Real.pi / 4) =
      Real.sqrt 2 / 2 := by
    intro k
    have hc : Real.cos (((k + 1 : ZMod 8).val : ℝ) * Real.pi / 4) =
        Real.cos ((k.val : ℝ) * Real.pi / 4 + Real.pi / 4) := by
      have := cos_zmod8 ((k.val : ℤ) + 1)
      have hz : (((k.val : ℤ) + 1 : ℤ) : ZMod 8) = k + 1 := by simp
      rw [hz] at this; rw [this]; congr 1; push_cast; ring
    have hs : Real.sin (((k + 1 : ZMod 8).val : ℝ) * Real.pi / 4) =
        Real.sin ((k.val : ℝ) * Real.pi / 4 + Real.pi / 4) := by
      have := sin_zmod8 ((k.val : ℤ) + 1)
      have hz : (((k.val : ℤ) + 1 : ℤ) : ZMod 8) = k + 1 := by simp
      rw [hz] at this; rw [this]; congr 1; push_cast; ring
    rw [hc, hs, ← Real.cos_sub]
    have harg : (k.val : ℝ) * Real.pi / 4 - ((k.val : ℝ) * Real.pi / 4 + Real.pi / 4) =
        -(Real.pi / 4) := by ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_four]
  have hsq : ‖t0 • (⟨false, m⟩ : Q16).toQuat + t1 • (⟨false, m + 1⟩ : Q16).toQuat +
      s0 • (⟨true, n⟩ : Q16).toQuat + s1 • (⟨true, n + 1⟩ : Q16).toQuat‖ ^ 2 ≥ 1 / 4 := by
    rw [quat_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Q16.toQuat, mkQ_0, mkQ_1, mkQ_2, mkQ_3,
      mul_zero, add_zero, zero_add]
    have hm1 := Real.cos_sq_add_sin_sq ((m.val : ℝ) * Real.pi / 4)
    have hm2 := Real.cos_sq_add_sin_sq (((m + 1 : ZMod 8).val : ℝ) * Real.pi / 4)
    have hn1 := Real.cos_sq_add_sin_sq ((n.val : ℝ) * Real.pi / 4)
    have hn2 := Real.cos_sq_add_sin_sq (((n + 1 : ZMod 8).val : ℝ) * Real.pi / 4)
    have hdm := hcos_add m
    have hdn := hcos_add n
    have h1 : (t0 * Real.cos ((m.val : ℝ) * Real.pi / 4) +
        t1 * Real.cos (((m + 1 : ZMod 8).val : ℝ) * Real.pi / 4)) ^ 2 +
        (t0 * Real.sin ((m.val : ℝ) * Real.pi / 4) +
        t1 * Real.sin (((m + 1 : ZMod 8).val : ℝ) * Real.pi / 4)) ^ 2 =
        t0 ^ 2 + t1 ^ 2 + 2 * t0 * t1 * (Real.sqrt 2 / 2) := by
      linear_combination t0 ^ 2 * hm1 + t1 ^ 2 * hm2 + 2 * t0 * t1 * hdm
    have h2 : (s0 * Real.cos ((n.val : ℝ) * Real.pi / 4) +
        s1 * Real.cos (((n + 1 : ZMod 8).val : ℝ) * Real.pi / 4)) ^ 2 +
        (s0 * Real.sin ((n.val : ℝ) * Real.pi / 4) +
        s1 * Real.sin (((n + 1 : ZMod 8).val : ℝ) * Real.pi / 4)) ^ 2 =
        s0 ^ 2 + s1 ^ 2 + 2 * s0 * s1 * (Real.sqrt 2 / 2) := by
      linear_combination s0 ^ 2 * hn1 + s1 ^ 2 * hn2 + 2 * s0 * s1 * hdn
    have hcs : 1 / 4 ≤ t0 ^ 2 + t1 ^ 2 + s0 ^ 2 + s1 ^ 2 := by
      nlinarith [sq_nonneg (t0 - t1), sq_nonneg (t0 - s0), sq_nonneg (t0 - s1),
        sq_nonneg (t1 - s0), sq_nonneg (t1 - s1), sq_nonneg (s0 - s1)]
    have hsq2 : 0 ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith [mul_nonneg (mul_nonneg ht0 ht1) hsq2, mul_nonneg (mul_nonneg hs0 hs1) hsq2]
  nlinarith [norm_nonneg (t0 • (⟨false, m⟩ : Q16).toQuat + t1 • (⟨false, m + 1⟩ : Q16).toQuat +
    s0 • (⟨true, n⟩ : Q16).toQuat + s1 • (⟨true, n + 1⟩ : Q16).toQuat)]

/-- A pure 3-dimensional `Q₁₆`-equivariant simplicial pseudomanifold embedded in `ℝ⁴`, with a
bundled transversal `R` of tetrahedron orbits and vertices in distinct `Q₁₆`-orbits on every
tetrahedron. -/
structure GComplex (V : Type) [DecidableEq V] where
  act : V → Q16 → V
  act_one : ∀ v, act v 1 = v
  act_mul : ∀ v g h, act (act v g) h = act v (g * h)
  tets : Finset (Finset V)
  R : Finset (Finset V)
  tet_card : ∀ σ ∈ tets, σ.card = 4
  tet_act : ∀ σ ∈ tets, ∀ g, actSet act σ g ∈ tets
  act_free : ∀ σ ∈ tets, ∀ v ∈ σ, ∀ g, act v g = v → g = 1
  tet_distinct_orbits : ∀ σ ∈ tets, ∀ u ∈ σ, ∀ v ∈ σ, ∀ g, act u g = v → u = v
  even_tri : ∀ F : Finset V, F.card = 3 → Even (tets.filter (fun σ => F ⊆ σ)).card
  R_sub : R ⊆ tets
  R_cover : ∀ σ ∈ tets, ∃ τ ∈ R, ∃ g, actSet act τ g = σ
  R_unique : ∀ τ₁ ∈ R, ∀ τ₂ ∈ R, ∀ g, actSet act τ₁ g = τ₂ → τ₁ = τ₂
  pos : V → Quat
  pos_act : ∀ v g, pos (act v g) = qmul (pos v) g.toQuat
  tet_in_base : ∀ σ ∈ tets, ∃ m n : ZMod 8, ∀ v ∈ σ, InTetConv m n (pos v)

/-- All vertices appearing in some tetrahedron of `K`. -/
def GComplex.verts {V : Type} [DecidableEq V] (K : GComplex V) : Finset V := K.tets.biUnion id

lemma GComplex.mem_verts_iff {V : Type} [DecidableEq V] (K : GComplex V) {v : V} :
    v ∈ K.verts ↔ ∃ σ ∈ K.tets, v ∈ σ := by
  simp [GComplex.verts]

lemma GComplex.verts_act {V : Type} [DecidableEq V] (K : GComplex V) {v : V} (hv : v ∈ K.verts)
    (g : Q16) : K.act v g ∈ K.verts := by
  rw [K.mem_verts_iff] at hv ⊢
  obtain ⟨σ, hσ, hvσ⟩ := hv
  exact ⟨actSet K.act σ g, K.tet_act σ hσ g, Finset.mem_image_of_mem _ hvσ⟩

lemma GComplex.act_free_on_verts {V : Type} [DecidableEq V] (K : GComplex V) {v : V}
    (hv : v ∈ K.verts) {g : Q16} (h : K.act v g = v) : g = 1 := by
  rw [K.mem_verts_iff] at hv
  obtain ⟨σ, hσ, hvσ⟩ := hv
  exact K.act_free σ hσ v hvσ g h

lemma GComplex.actSet_sub_tet_eq_one {V : Type} [DecidableEq V] (K : GComplex V) {σ : Finset V}
    (hσ : σ ∈ K.tets) {F : Finset V} (hne : F.Nonempty) (hF : F ⊆ σ) {g : Q16}
    (hFg : actSet K.act F g ⊆ σ) : g = 1 := by
  obtain ⟨v, hv⟩ := hne
  have hv1 : v ∈ σ := hF hv
  have hv2 : K.act v g ∈ σ := hFg (Finset.mem_image_of_mem _ hv)
  have heq : v = K.act v g := K.tet_distinct_orbits σ hσ v hv1 (K.act v g) hv2 g rfl
  exact K.act_free σ hσ v hv1 g heq.symm

lemma GComplex.tet_act_free {V : Type} [DecidableEq V] (K : GComplex V) {σ : Finset V}
    (hσ : σ ∈ K.tets) {g : Q16} (h : actSet K.act σ g = σ) : g = 1 := by
  have hne : σ.Nonempty := Finset.card_pos.mp (by rw [K.tet_card σ hσ]; norm_num)
  exact K.actSet_sub_tet_eq_one hσ hne Subset.rfl (le_of_eq h)

/-- Predicate stating that `v0, v1, v2, v3` are the vertices of `σ` in strictly increasing
`ord`-order. -/
def ordered4 {V : Type*} [DecidableEq V] (ord : V → ℕ) (σ : Finset V) (v0 v1 v2 v3 : V) : Prop :=
  σ = {v0, v1, v2, v3} ∧ ord v0 < ord v1 ∧ ord v1 < ord v2 ∧ ord v2 < ord v3

/-- Predicate stating that `a, b, c` are the vertices of `F` in strictly increasing `ord`-order. -/
def ordered3 {V : Type*} [DecidableEq V] (ord : V → ℕ) (F : Finset V) (a b c : V) : Prop :=
  F = {a, b, c} ∧ ord a < ord b ∧ ord b < ord c

lemma ordered4_unique {V : Type*} [DecidableEq V] {ord : V → ℕ} {σ : Finset V}
    {v0 v1 v2 v3 w0 w1 w2 w3 : V}
    (hv : ordered4 ord σ v0 v1 v2 v3) (hw : ordered4 ord σ w0 w1 w2 w3) :
    v0 = w0 ∧ v1 = w1 ∧ v2 = w2 ∧ v3 = w3 := by
  rcases hv with ⟨hσv, hv01, hv12, hv23⟩
  rcases hw with ⟨hσw, hw01, hw12, hw23⟩
  have hset : ({v0, v1, v2, v3} : Finset V) = {w0, w1, w2, w3} := hσv.symm.trans hσw
  have hv_mem : ∀ x ∈ ({v0, v1, v2, v3} : Finset V), x ∈ ({w0, w1, w2, w3} : Finset V) :=
    fun x hx => hset ▸ hx
  have hw_mem : ∀ x ∈ ({w0, w1, w2, w3} : Finset V), x ∈ ({v0, v1, v2, v3} : Finset V) :=
    fun x hx => hset.symm ▸ hx
  have h0 : v0 = w0 := by
    have h1 : ord w0 ≤ ord v0 := by
      have h := hv_mem v0 (by simp); simp at h; rcases h with rfl | rfl | rfl | rfl <;> omega
    have h2 : ord v0 ≤ ord w0 := by
      have h := hw_mem w0 (by simp); simp at h; rcases h with rfl | rfl | rfl | rfl <;> omega
    have h := hv_mem v0 (by simp); simp at h; rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
  subst h0
  have h1 : v1 = w1 := by
    have ha : ord w1 ≤ ord v1 := by
      have h := hv_mem v1 (by simp); simp at h; rcases h with h | rfl | rfl | rfl <;>
        first | (rw [h] at hv01; omega) | omega
    have hb : ord v1 ≤ ord w1 := by
      have h := hw_mem w1 (by simp); simp at h; rcases h with h | rfl | rfl | rfl <;>
        first | (rw [h] at hw01; omega) | omega
    have h := hv_mem v1 (by simp); simp at h; rcases h with h | rfl | rfl | rfl <;>
      first | rfl | (rw [h] at hv01; omega) | omega
  subst h1
  have h2 : v2 = w2 := by
    have ha : ord w2 ≤ ord v2 := by
      have h := hv_mem v2 (by simp); simp at h; rcases h with h | h | rfl | rfl
      · subst h; omega
      · subst h; omega
      · omega
      · omega
    have hb : ord v2 ≤ ord w2 := by
      have h := hw_mem w2 (by simp); simp at h; rcases h with h | h | rfl | rfl
      · subst h; omega
      · subst h; omega
      · omega
      · omega
    have h := hv_mem v2 (by simp); simp at h; rcases h with h | h | rfl | rfl
    · subst h; omega
    · subst h; omega
    · rfl
    · omega
  subst h2
  have h3 : v3 = w3 := by
    have h := hv_mem v3 (by simp); simp at h; rcases h with h | h | h | rfl
    · subst h; omega
    · subst h; omega
    · subst h; omega
    · rfl
  exact ⟨rfl, rfl, rfl, h3⟩

lemma ordered3_unique {V : Type*} [DecidableEq V] {ord : V → ℕ} {F : Finset V}
    {a b c a' b' c' : V}
    (hv : ordered3 ord F a b c) (hw : ordered3 ord F a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  rcases hv with ⟨hFv, hab, hbc⟩
  rcases hw with ⟨hFw, hab', hbc'⟩
  have hset : ({a, b, c} : Finset V) = {a', b', c'} := hFv.symm.trans hFw
  have hv_mem : ∀ x ∈ ({a, b, c} : Finset V), x ∈ ({a', b', c'} : Finset V) :=
    fun x hx => hset ▸ hx
  have hw_mem : ∀ x ∈ ({a', b', c'} : Finset V), x ∈ ({a, b, c} : Finset V) :=
    fun x hx => hset.symm ▸ hx
  have ha : a = a' := by
    have h1 : ord a' ≤ ord a := by
      have h := hv_mem a (by simp); simp at h; rcases h with rfl | rfl | rfl <;> omega
    have h2 : ord a ≤ ord a' := by
      have h := hw_mem a' (by simp); simp at h; rcases h with rfl | rfl | rfl <;> omega
    have h := hv_mem a (by simp); simp at h; rcases h with rfl | rfl | rfl <;> first | rfl | omega
  subst ha
  have hb : b = b' := by
    have h1 : ord b' ≤ ord b := by
      have h := hv_mem b (by simp); simp at h; rcases h with h | rfl | rfl
      · subst h; omega
      · omega
      · omega
    have h2 : ord b ≤ ord b' := by
      have h := hw_mem b' (by simp); simp at h; rcases h with h | rfl | rfl
      · subst h; omega
      · omega
      · omega
    have h := hv_mem b (by simp); simp at h; rcases h with h | rfl | rfl
    · subst h; omega
    · rfl
    · omega
  subst hb
  have hc : c = c' := by
    have h := hv_mem c (by simp); simp at h; rcases h with h | h | rfl
    · subst h; omega
    · subst h; omega
    · rfl
  exact ⟨rfl, rfl, hc⟩

lemma exists_ordered4 {V : Type*} [DecidableEq V] (ord : V → ℕ) {σ : Finset V}
    (hcard : σ.card = 4) (hinj : Set.InjOn ord (σ : Set V)) :
    ∃ v0 v1 v2 v3, ordered4 ord σ v0 v1 v2 v3 := by
  have hpick : ∀ s : Finset V, s.Nonempty → Set.InjOn ord (s : Set V) →
      ∃ m ∈ s, ∀ x ∈ s.erase m, ord m < ord x := by
    intro s hne hs
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s ord hne
    refine ⟨m, hm, fun x hx => ?_⟩
    have hxmem : x ∈ s := Finset.mem_of_mem_erase hx
    have hxne : x ≠ m := Finset.ne_of_mem_erase hx
    have hle : ord m ≤ ord x := hmin x hxmem
    have hne' : ord m ≠ ord x := fun h => hxne (hs hxmem hm h.symm)
    omega
  obtain ⟨v0, hv0, hmin0⟩ := hpick σ (Finset.card_pos.mp (by omega)) hinj
  let s1 := σ.erase v0
  have hs1_card : s1.card = 3 := by rw [Finset.card_erase_of_mem hv0, hcard]
  have hs1_inj : Set.InjOn ord (s1 : Set V) := hinj.mono (by simp [s1])
  obtain ⟨v1, hv1, hmin1⟩ := hpick s1 (Finset.card_pos.mp (by omega)) hs1_inj
  let s2 := s1.erase v1
  have hs2_card : s2.card = 2 := by rw [Finset.card_erase_of_mem hv1, hs1_card]
  have hs2_inj : Set.InjOn ord (s2 : Set V) := hs1_inj.mono (by simp [s2])
  obtain ⟨v2, hv2, hmin2⟩ := hpick s2 (Finset.card_pos.mp (by omega)) hs2_inj
  let s3 := s2.erase v2
  have hs3_card : s3.card = 1 := by rw [Finset.card_erase_of_mem hv2, hs2_card]
  obtain ⟨v3, hs3_eq⟩ := Finset.card_eq_one.mp hs3_card
  have hv3 : v3 ∈ s3 := by rw [hs3_eq]; simp
  refine ⟨v0, v1, v2, v3, ?_, hmin0 v1 hv1, hmin1 v2 hv2, hmin2 v3 hv3⟩
  have h2 : s2 = insert v2 s3 := (Finset.insert_erase hv2).symm
  have h1 : s1 = insert v1 s2 := (Finset.insert_erase hv1).symm
  have h0 : σ = insert v0 s1 := (Finset.insert_erase hv0).symm
  rw [h0, h1, h2, hs3_eq]

/-- Value of `(ω_s ⌣ ω_s ⌣ ω_s)` on an ordered 3-simplex `σ`. -/
def tetTerm {V : Type*} [DecidableEq V] (s : V → ZMod 2) (ord : V → ℕ) (σ : Finset V) : ZMod 2 :=
  open Classical in
  if h : ∃ q : V × V × V × V, ordered4 ord σ q.1 q.2.1 q.2.2.1 q.2.2.2 then
    let q := h.choose
    (s q.1 + s q.2.1) * (s q.2.1 + s q.2.2.1) * (s q.2.2.1 + s q.2.2.2)
  else 0

lemma tetTerm_eq {V : Type*} [DecidableEq V] (s : V → ZMod 2) (ord : V → ℕ)
    {σ : Finset V} {v0 v1 v2 v3 : V} (h : ordered4 ord σ v0 v1 v2 v3) :
    tetTerm s ord σ = (s v0 + s v1) * (s v1 + s v2) * (s v2 + s v3) := by
  classical
  have hex : ∃ q : V × V × V × V, ordered4 ord σ q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    ⟨(v0, v1, v2, v3), h⟩
  simp only [tetTerm, hex, ↓reduceDIte]
  obtain ⟨h0, h1, h2, h3⟩ := ordered4_unique hex.choose_spec h
  rw [h0, h1, h2, h3]

/-- Value of the 2-cochain primitive `η` on a 3-element face `F`. -/
def faceEta {V : Type*} [DecidableEq V] (s s' : V → ZMod 2) (ord : V → ℕ) (F : Finset V) : ZMod 2 :=
  open Classical in
  if h : ∃ q : V × V × V, ordered3 ord F q.1 q.2.1 q.2.2 then
    let q := h.choose
    etaVal (s q.1) (s q.2.1) (s q.2.2) (s' q.1) (s' q.2.1) (s' q.2.2)
  else 0

lemma faceEta_eq {V : Type*} [DecidableEq V] (s s' : V → ZMod 2) (ord : V → ℕ)
    {F : Finset V} {a b c : V} (h : ordered3 ord F a b c) :
    faceEta s s' ord F = etaVal (s a) (s b) (s c) (s' a) (s' b) (s' c) := by
  classical
  have hex : ∃ q : V × V × V, ordered3 ord F q.1 q.2.1 q.2.2 := ⟨(a, b, c), h⟩
  simp only [faceEta, hex, ↓reduceDIte]
  obtain ⟨h0, h1, h2⟩ := ordered3_unique hex.choose_spec h
  rw [h0, h1, h2]

/-- A `χ`-equivariant sign function on the vertices of `K`. -/
def IsEquivSign {V : Type} [DecidableEq V] (K : GComplex V) (s : V → ZMod 2) : Prop :=
  ∀ v ∈ K.verts, ∀ g, s (K.act v g) = s v + g.chi

/-- A `Q₁₆`-invariant vertex rank function separating distinct `Q₁₆`-orbits in `K.verts`. -/
def IsValidOrd {V : Type} [DecidableEq V] (K : GComplex V) (ord : V → ℕ) : Prop :=
  (∀ v ∈ K.verts, ∀ g, ord (K.act v g) = ord v) ∧
  (∀ u ∈ K.verts, ∀ v ∈ K.verts, ord u = ord v → ∃ g, K.act u g = v)

lemma IsValidOrd.injOn_tet {V : Type} [DecidableEq V] {K : GComplex V} {ord : V → ℕ}
    (hord : IsValidOrd K ord) {σ : Finset V} (hσ : σ ∈ K.tets) : Set.InjOn ord (σ : Set V) := by
  intro u hu v hv huv
  have hu' : u ∈ K.verts := K.mem_verts_iff.mpr ⟨σ, hσ, hu⟩
  have hv' : v ∈ K.verts := K.mem_verts_iff.mpr ⟨σ, hσ, hv⟩
  obtain ⟨g, hg⟩ := hord.2 u hu' v hv' huv
  exact K.tet_distinct_orbits σ hσ u hu v hv g hg

/-- The mod-2 cup-cube invariant `I(K, s, ord) ∈ ZMod 2`. -/
def mod2Inv {V : Type} [DecidableEq V] (K : GComplex V) (s : V → ZMod 2) (ord : V → ℕ) : ZMod 2 :=
  ∑ σ ∈ K.R, tetTerm s ord σ

lemma min'_congr {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
    s.min' hs = t.min' ht := by subst h; rfl

/-- Universal construction of a valid orbit ordering respecting any `Q₁₆`-invariant function `f`. -/
lemma exists_validOrd_respecting {V : Type} [DecidableEq V] (K : GComplex V) (f : V → ℕ)
    (hf : ∀ v ∈ K.verts, ∀ g, f (K.act v g) = f v) :
    ∃ ord : V → ℕ, IsValidOrd K ord ∧
      ∀ u ∈ K.verts, ∀ v ∈ K.verts, f u < f v → ord u < ord v := by
  classical
  let e : K.verts ≃ Fin K.verts.card := K.verts.equivFin
  let M : ℕ := K.verts.card + 1
  let orbId : V → ℕ := fun v =>
    if hv : v ∈ K.verts then
      ((Finset.univ : Finset Q16).image fun g => (e ⟨K.act v g, K.verts_act hv g⟩).val).min'
        (Finset.image_nonempty.mpr ⟨1, Finset.mem_univ _⟩)
    else 0
  have horb_inv : ∀ v ∈ K.verts, ∀ g, orbId (K.act v g) = orbId v := by
    intro v hv g
    have hvg : K.act v g ∈ K.verts := K.verts_act hv g
    simp only [orbId, hv, hvg, ↓reduceDIte]
    apply min'_congr
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨g * h, congrArg (fun x => (e x).val) (Subtype.ext (K.act_mul v g h).symm)⟩
    · rintro ⟨h, rfl⟩
      exact ⟨g⁻¹ * h, congrArg (fun x => (e x).val)
        (Subtype.ext (show K.act (K.act v g) (g⁻¹ * h) = K.act v h by
          rw [K.act_mul, mul_inv_cancel_left]))⟩
  have horb_lt : ∀ v, orbId v < M := by
    intro v
    by_cases hv : v ∈ K.verts
    · simp only [orbId, hv, ↓reduceDIte]
      have hmem := Finset.min'_mem
        ((Finset.univ : Finset Q16).image fun g => (e ⟨K.act v g, K.verts_act hv g⟩).val)
        (Finset.image_nonempty.mpr ⟨1, Finset.mem_univ _⟩)
      rw [Finset.mem_image] at hmem
      obtain ⟨g, _, hg⟩ := hmem
      rw [← hg]
      exact Nat.lt_succ_of_lt (e ⟨K.act v g, K.verts_act hv g⟩).isLt
    · simp only [orbId, hv, ↓reduceDIte]; omega
  have horb_inj : ∀ u ∈ K.verts, ∀ v ∈ K.verts, orbId u = orbId v → ∃ g, K.act u g = v := by
    intro u hu v hv heq
    have hmu := Finset.min'_mem
      ((Finset.univ : Finset Q16).image fun g => (e ⟨K.act u g, K.verts_act hu g⟩).val)
      (Finset.image_nonempty.mpr ⟨1, Finset.mem_univ _⟩)
    have hmv := Finset.min'_mem
      ((Finset.univ : Finset Q16).image fun g => (e ⟨K.act v g, K.verts_act hv g⟩).val)
      (Finset.image_nonempty.mpr ⟨1, Finset.mem_univ _⟩)
    simp only [orbId, hu, hv, ↓reduceDIte] at heq
    rw [Finset.mem_image] at hmu hmv
    obtain ⟨gu, _, hgu⟩ := hmu
    obtain ⟨gv, _, hgv⟩ := hmv
    have hval : (e ⟨K.act u gu, K.verts_act hu gu⟩).val =
        (e ⟨K.act v gv, K.verts_act hv gv⟩).val := by rw [hgu, heq, ← hgv]
    have hsub : (⟨K.act u gu, K.verts_act hu gu⟩ : K.verts) =
        ⟨K.act v gv, K.verts_act hv gv⟩ := e.injective (Fin.ext hval)
    have hact : K.act u gu = K.act v gv := congrArg Subtype.val hsub
    refine ⟨gu * gv⁻¹, ?_⟩
    rw [← K.act_mul, hact, K.act_mul, mul_inv_cancel, K.act_one]
  refine ⟨fun v => f v * M + orbId v, ⟨?_, ?_⟩, ?_⟩
  · intro v hv g; dsimp only; rw [hf v hv g, horb_inv v hv g]
  · intro u hu v hv heq
    have hlu := horb_lt u
    have hlv := horb_lt v
    have h1 : orbId u = orbId v := by
      have hmod := congrArg (· % M) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hlu, Nat.mod_eq_of_lt hlv] at hmod
      exact hmod
    exact horb_inj u hu v hv h1
  · intro u _ v _ hlt
    have hlu := horb_lt u
    have hlv := horb_lt v
    have : (f u + 1) * M ≤ f v * M := Nat.mul_le_mul_right M hlt
    nlinarith

/-- Universal construction of a transversal for any `Q₁₆`-invariant `Finset` with a free action. -/
lemma exists_transversal {α : Type*} [DecidableEq α] (act : α → Q16 → α)
    (h1 : ∀ x, act x 1 = x) (hmul : ∀ x g h, act (act x g) h = act x (g * h))
    (S : Finset α) (hinv : ∀ x ∈ S, ∀ g, act x g ∈ S) :
    ∃ R_S ⊆ S, (∀ x ∈ S, ∃ y ∈ R_S, ∃ g, act y g = x) ∧
      (∀ y₁ ∈ R_S, ∀ y₂ ∈ R_S, ∀ g, act y₁ g = y₂ → y₁ = y₂) := by
  classical
  let e : S ≃ Fin S.card := S.equivFin
  let R_S : Finset α := S.filter fun x =>
    if hx : x ∈ S then
      ∀ g : Q16, (e ⟨x, hx⟩).val ≤ (e ⟨act x g, hinv x hx g⟩).val
    else False
  refine ⟨R_S, Finset.filter_subset _ S, ?_, ?_⟩
  · intro x hx
    let vals : Finset ℕ := (Finset.univ : Finset Q16).image fun g =>
      (e ⟨act x g, hinv x hx g⟩).val
    have hne : vals.Nonempty := Finset.image_nonempty.mpr ⟨1, Finset.mem_univ _⟩
    have hmem := Finset.min'_mem vals hne
    rw [Finset.mem_image] at hmem
    obtain ⟨g0, _, hg0⟩ := hmem
    refine ⟨act x g0, ?_, g0⁻¹, by rw [hmul, mul_inv_cancel, h1]⟩
    rw [Finset.mem_filter]
    refine ⟨hinv x hx g0, ?_⟩
    simp only [hinv x hx g0, ↓reduceDIte]
    intro g
    rw [hg0]
    have hmin := Finset.min'_le vals (e ⟨act x (g0 * g), hinv x hx (g0 * g)⟩).val
      (Finset.mem_image.mpr ⟨g0 * g, Finset.mem_univ _, rfl⟩)
    simpa [hmul] using hmin
  · intro y₁ hy₁ y₂ hy₂ g hg
    rw [Finset.mem_filter] at hy₁ hy₂
    obtain ⟨hy₁S, hmin₁⟩ := hy₁
    obtain ⟨hy₂S, hmin₂⟩ := hy₂
    simp only [hy₁S, hy₂S, ↓reduceDIte] at hmin₁ hmin₂
    have hle1 : (e ⟨y₁, hy₁S⟩).val ≤ (e ⟨y₂, hy₂S⟩).val := by
      simpa [hg] using hmin₁ g
    have hle2 : (e ⟨y₂, hy₂S⟩).val ≤ (e ⟨y₁, hy₁S⟩).val := by
      have hg' : act y₂ g⁻¹ = y₁ := by rw [← hg, hmul, mul_inv_cancel, h1]
      simpa [hg'] using hmin₂ g⁻¹
    have heq : (⟨y₁, hy₁S⟩ : S) = ⟨y₂, hy₂S⟩ := e.injective (Fin.ext (le_antisymm hle1 hle2))
    exact congrArg Subtype.val heq

/-- Master orbit double-counting identity powering both Theorem A and Theorem B. -/
lemma orbit_double_count {V : Type} [DecidableEq V] (K : GComplex V) (S : Finset (Finset V))
    (hS_ne : ∀ F ∈ S, F.Nonempty)
    (hS_inv : ∀ F ∈ S, ∀ g : Q16, actSet K.act F g ∈ S)
    (Φ : Finset V → Finset V → ZMod 2)
    (hΦ_inv : ∀ σ ∈ K.tets, ∀ F ∈ S, F ⊆ σ → ∀ g,
      Φ (actSet K.act σ g) (actSet K.act F g) = Φ σ F) :
    ∃ R_S ⊆ S,
      ∑ σ ∈ K.R, ∑ F ∈ σ.powerset.filter (· ∈ S), Φ σ F =
      ∑ F0 ∈ R_S, ∑ τ ∈ K.tets.filter (F0 ⊆ ·), Φ τ F0 := by
  classical
  obtain ⟨R_S, hRS_sub, hRS_cov, hRS_uniq⟩ :=
    exists_transversal (actSet K.act) (actSet_one K.act K.act_one) (actSet_mul K.act K.act_mul)
      S hS_inv
  refine ⟨R_S, hRS_sub, ?_⟩
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let A := K.R.sigma fun σ => σ.powerset.filter (· ∈ S)
  let B := R_S.sigma fun F0 => K.tets.filter (F0 ⊆ ·)
  have hmap_ex : ∀ x ∈ A, ∃ y ∈ B, ∃ g : Q16,
      actSet K.act y.1 g = x.2 ∧ actSet K.act y.2 g = x.1 := by
    intro ⟨σ, F⟩ hx
    simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
    obtain ⟨hσR, hFσ, hFS⟩ := hx
    obtain ⟨F0, hF0R, g, hg⟩ := hRS_cov F hFS
    have hτ : actSet K.act σ g⁻¹ ∈ K.tets := K.tet_act σ (K.R_sub hσR) g⁻¹
    have hF0τ : F0 ⊆ actSet K.act σ g⁻¹ := by
      have := actSet_subset K.act hFσ g⁻¹
      rwa [← hg, actSet_mul K.act K.act_mul, mul_inv_cancel, actSet_one K.act K.act_one] at this
    refine ⟨⟨F0, actSet K.act σ g⁻¹⟩, ?_, g, hg, ?_⟩
    · simp only [B, Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hF0R, hτ, hF0τ⟩
    · rw [actSet_mul K.act K.act_mul, inv_mul_cancel, actSet_one K.act K.act_one]
  refine Finset.sum_bij (fun x hx => (hmap_ex x hx).choose) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hmap_ex x hx).choose_spec.1
  · intro x1 hx1 x2 hx2 hEq
    set y1 := (hmap_ex x1 hx1).choose
    set y2 := (hmap_ex x2 hx2).choose
    obtain ⟨hy1B, g1, hg1F, hg1σ⟩ := (hmap_ex x1 hx1).choose_spec
    obtain ⟨hy2B, g2, hg2F, hg2σ⟩ := (hmap_ex x2 hx2).choose_spec
    change y1 = y2 at hEq
    change actSet K.act y1.1 g1 = x1.2 at hg1F
    change actSet K.act y1.2 g1 = x1.1 at hg1σ
    change actSet K.act y2.1 g2 = x2.2 at hg2F
    change actSet K.act y2.2 g2 = x2.1 at hg2σ
    rw [hEq] at hg1F hg1σ
    have hx1R : x1.1 ∈ K.R := (Finset.mem_sigma.mp hx1).1
    have hx2R : x2.1 ∈ K.R := (Finset.mem_sigma.mp hx2).1
    have hσeq : actSet K.act x1.1 (g1⁻¹ * g2) = x2.1 := by
      rw [← hg1σ, actSet_mul K.act K.act_mul, mul_inv_cancel_left, hg2σ]
    have hx12_fst : x1.1 = x2.1 := K.R_unique x1.1 hx1R x2.1 hx2R (g1⁻¹ * g2) hσeq
    have hg12_eq : g1⁻¹ * g2 = 1 := by
      rw [hx12_fst] at hσeq
      exact K.tet_act_free (K.R_sub hx2R) hσeq
    have hg_eq : g1 = g2 := by
      have := congrArg (g1 * ·) hg12_eq
      simpa using this.symm
    have hx12_snd : x1.2 = x2.2 := by rw [← hg1F, hg_eq, hg2F]
    cases x1; cases x2; simp only at hx12_fst hx12_snd; subst hx12_fst; subst hx12_snd; rfl
  · intro ⟨F0, τ⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter] at hy
    obtain ⟨hF0R, hτtets, hF0τ⟩ := hy
    obtain ⟨σ, hσR, g, hg⟩ := K.R_cover τ hτtets
    have hFsub : actSet K.act F0 g⁻¹ ⊆ σ := by
      have := actSet_subset K.act hF0τ g⁻¹
      rwa [← hg, actSet_mul K.act K.act_mul, mul_inv_cancel, actSet_one K.act K.act_one] at this
    have hFS : actSet K.act F0 g⁻¹ ∈ S := hS_inv F0 (hRS_sub hF0R) g⁻¹
    have hxA : (⟨σ, actSet K.act F0 g⁻¹⟩ : Sigma _) ∈ A := by
      simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hσR, hFsub, hFS⟩
    refine ⟨⟨σ, actSet K.act F0 g⁻¹⟩, hxA, ?_⟩
    set y' := (hmap_ex ⟨σ, actSet K.act F0 g⁻¹⟩ hxA).choose
    obtain ⟨hy'B, g', hg'F, hg'σ⟩ := (hmap_ex ⟨σ, actSet K.act F0 g⁻¹⟩ hxA).choose_spec
    change y' ∈ B at hy'B
    change actSet K.act y'.1 g' = actSet K.act F0 g⁻¹ at hg'F
    change actSet K.act y'.2 g' = σ at hg'σ
    simp only [B, Finset.mem_sigma, Finset.mem_filter] at hy'B
    have hF0_eq : y'.1 = F0 := by
      have hact : actSet K.act y'.1 (g' * g) = F0 := by
        rw [← actSet_mul K.act K.act_mul, hg'F, actSet_mul K.act K.act_mul,
          inv_mul_cancel, actSet_one K.act K.act_one]
      exact hRS_uniq y'.1 hy'B.1 F0 hF0R (g' * g) hact
    have hg'_eq : g' = g⁻¹ := by
      have hF0ne : F0.Nonempty := hS_ne F0 (hRS_sub hF0R)
      have h1 : actSet K.act y'.1 (g' * g) = F0 := by
        rw [← actSet_mul K.act K.act_mul, hg'F, actSet_mul K.act K.act_mul,
          inv_mul_cancel, actSet_one K.act K.act_one]
      rw [hF0_eq] at h1
      have hgg : g' * g = 1 :=
        K.actSet_sub_tet_eq_one hτtets hF0ne hF0τ (by rw [h1]; exact hF0τ)
      have := congrArg (· * g⁻¹) hgg
      simpa [mul_assoc] using this
    have hτ_eq : y'.2 = τ := by
      have h1 : actSet K.act y'.2 g' = actSet K.act τ g' := by
        rw [hg'σ, hg'_eq, ← hg, actSet_mul K.act K.act_mul, mul_inv_cancel,
          actSet_one K.act K.act_one]
      have h2 := congrArg (fun t => actSet K.act t g'⁻¹) h1
      rw [actSet_mul K.act K.act_mul, actSet_mul K.act K.act_mul, mul_inv_cancel,
        actSet_one K.act K.act_one, actSet_one K.act K.act_one] at h2
      exact h2
    exact Sigma.ext hF0_eq (heq_of_eq hτ_eq)
  · intro x hx
    set y := (hmap_ex x hx).choose
    obtain ⟨hyB, g, hgF, hgσ⟩ := (hmap_ex x hx).choose_spec
    change y ∈ B at hyB
    change actSet K.act y.1 g = x.2 at hgF
    change actSet K.act y.2 g = x.1 at hgσ
    simp only [B, Finset.mem_sigma, Finset.mem_filter] at hyB
    rw [← hgσ, ← hgF, hΦ_inv y.2 hyB.2.1 y.1 (hRS_sub hyB.1) hyB.2.2 g]

/-- Helper: pointwise coboundary identity on a single 3-simplex `σ` for Theorem A. -/
lemma indep_sign_pointwise {V : Type} [DecidableEq V] (K : GComplex V) (s s' : V → ZMod 2)
    (ord : V → ℕ) (hord : IsValidOrd K ord) {σ : Finset V} (hσ : σ ∈ K.tets) :
    let S : Finset (Finset V) := K.tets.biUnion fun τ => τ.powerset.filter (fun F => F.card = 3)
    tetTerm s' ord σ + tetTerm s ord σ = ∑ F ∈ σ.powerset.filter (· ∈ S), faceEta s s' ord F := by
  classical
  intro S
  have hS_mem : ∀ F : Finset V, F ∈ S ↔ F.card = 3 ∧ ∃ τ ∈ K.tets, F ⊆ τ := by
    intro F
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨τ, hτ, h1, h2⟩ => ⟨h2, τ, hτ, h1⟩, fun ⟨h2, τ, hτ, h1⟩ => ⟨τ, hτ, h1, h2⟩⟩
  obtain ⟨v0, v1, v2, v3, hord4⟩ := exists_ordered4 ord (K.tet_card σ hσ) (hord.injOn_tet hσ)
  rw [tetTerm_eq s' ord hord4, tetTerm_eq s ord hord4, zmod2_cube_diff]
  rcases hord4 with ⟨hσeq, h01, h12, h23⟩
  have hne01 : v0 ≠ v1 := fun h => by rw [h] at h01; omega
  have hne02 : v0 ≠ v2 := fun h => by rw [h] at h01; omega
  have hne03 : v0 ≠ v3 := fun h => by rw [h] at h01; omega
  have hne12 : v1 ≠ v2 := fun h => by rw [h] at h12; omega
  have hne13 : v1 ≠ v3 := fun h => by rw [h] at h12; omega
  have hne23 : v2 ≠ v3 := fun h => by rw [h] at h23; omega
  let F0 : Finset V := {v1, v2, v3}
  let F1 : Finset V := {v0, v2, v3}
  let F2 : Finset V := {v0, v1, v3}
  let F3 : Finset V := {v0, v1, v2}
  have hfaces : σ.powerset.filter (· ∈ S) = {F0, F1, F2, F3} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, hS_mem, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hFσ, hcard, _⟩
      have hdiff : (σ \ F).card = 1 := by
        rw [Finset.card_sdiff_of_subset hFσ, K.tet_card σ hσ, hcard]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
      have hFeq : F = σ.erase x := by
        ext y
        have hxmem : x ∈ σ \ F := by rw [hx]; simp
        simp only [Finset.mem_erase]
        constructor
        · intro hy
          refine ⟨fun h => ?_, hFσ hy⟩
          subst h; exact (Finset.mem_sdiff.mp hxmem).2 hy
        · rintro ⟨hne, hyσ⟩
          by_contra hyF
          have : y ∈ σ \ F := Finset.mem_sdiff.mpr ⟨hyσ, hyF⟩
          rw [hx, Finset.mem_singleton] at this
          exact hne this
      have hxσ : x ∈ σ := (Finset.mem_sdiff.mp (by rw [hx]; simp : x ∈ σ \ F)).1
      rw [hσeq] at hxσ hFeq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
      rcases hxσ with rfl | rfl | rfl | rfl
      · left; rw [hFeq]; ext y
        simp only [F0, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne01.symm, hne02.symm, hne03.symm]
      · right; left; rw [hFeq]; ext y
        simp only [F1, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne01, hne12.symm, hne13.symm]
      · right; right; left; rw [hFeq]; ext y
        simp only [F2, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne02, hne12, hne23.symm]
      · right; right; right; rw [hFeq]; ext y
        simp only [F3, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne03, hne13, hne23]
    · intro hF
      have hsub0 : F0 ⊆ σ := by
        rw [hσeq]; intro x hx; simp only [F0, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hsub1 : F1 ⊆ σ := by
        rw [hσeq]; intro x hx; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hsub2 : F2 ⊆ σ := by
        rw [hσeq]; intro x hx; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      have hsub3 : F3 ⊆ σ := by
        rw [hσeq]; intro x hx; simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      rcases hF with rfl | rfl | rfl | rfl
      · exact ⟨hsub0, by simp [F0, hne12, hne13, hne23], σ, hσ, hsub0⟩
      · exact ⟨hsub1, by simp [F1, hne02, hne03, hne23], σ, hσ, hsub1⟩
      · exact ⟨hsub2, by simp [F2, hne01, hne03, hne13], σ, hσ, hsub2⟩
      · exact ⟨hsub3, by simp [F3, hne01, hne02, hne12], σ, hσ, hsub3⟩
  have hF01 : F0 ≠ F1 := fun h => by
    have : v0 ∈ F0 := by rw [h]; simp [F1]
    simp [F0, hne01, hne02, hne03] at this
  have hF02 : F0 ≠ F2 := fun h => by
    have : v0 ∈ F0 := by rw [h]; simp [F2]
    simp [F0, hne01, hne02, hne03] at this
  have hF03 : F0 ≠ F3 := fun h => by
    have : v0 ∈ F0 := by rw [h]; simp [F3]
    simp [F0, hne01, hne02, hne03] at this
  have hF12 : F1 ≠ F2 := fun h => by
    have : v1 ∈ F1 := by rw [h]; simp [F2]
    simp [F1, hne01.symm, hne12, hne13] at this
  have hF13 : F1 ≠ F3 := fun h => by
    have : v1 ∈ F1 := by rw [h]; simp [F3]
    simp [F1, hne01.symm, hne12, hne13] at this
  have hF23 : F2 ≠ F3 := fun h => by
    have : v2 ∈ F2 := by rw [h]; simp [F3]
    simp [F2, hne02.symm, hne12.symm, hne23] at this
  rw [hfaces, Finset.sum_insert (by simp [hF01, hF02, hF03]),
    Finset.sum_insert (by simp [hF12, hF13]),
    Finset.sum_insert (by simp [hF23]), Finset.sum_singleton]
  rw [faceEta_eq s s' ord ⟨rfl, h12, h23⟩,
    faceEta_eq s s' ord ⟨rfl, by omega, h23⟩,
    faceEta_eq s s' ord ⟨rfl, h01, by omega⟩,
    faceEta_eq s s' ord ⟨rfl, h01, h12⟩]
  ring

/-- **Theorem A**: `mod2Inv K s ord` is independent of the equivariant sign `s`. -/
theorem mod2Inv_indep_sign {V : Type} [DecidableEq V] (K : GComplex V) {s s' : V → ZMod 2}
    {ord : V → ℕ} (hs : IsEquivSign K s) (hs' : IsEquivSign K s') (hord : IsValidOrd K ord) :
    mod2Inv K s' ord = mod2Inv K s ord := by
  classical
  rw [zmod2_eq_iff]
  unfold mod2Inv
  rw [← Finset.sum_add_distrib]
  let S : Finset (Finset V) := K.tets.biUnion fun σ => σ.powerset.filter (fun F => F.card = 3)
  have hS_mem : ∀ F : Finset V, F ∈ S ↔ F.card = 3 ∧ ∃ σ ∈ K.tets, F ⊆ σ := by
    intro F
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨σ, hσ, h1, h2⟩ => ⟨h2, σ, hσ, h1⟩, fun ⟨h2, σ, hσ, h1⟩ => ⟨σ, hσ, h1, h2⟩⟩
  have hS_ne : ∀ F ∈ S, F.Nonempty := fun F hF =>
    Finset.card_pos.mp (by rw [(hS_mem F).mp hF |>.1]; norm_num)
  have hS_inv : ∀ F ∈ S, ∀ g : Q16, actSet K.act F g ∈ S := by
    intro F hF g
    obtain ⟨hcard, σ, hσ, hFσ⟩ := (hS_mem F).mp hF
    rw [hS_mem]
    exact ⟨by rw [actSet_card K.act K.act_one K.act_mul, hcard],
      actSet K.act σ g, K.tet_act σ hσ g, actSet_subset K.act hFσ g⟩
  have hEta_inv : ∀ F ∈ S, ∀ g, faceEta s s' ord (actSet K.act F g) = faceEta s s' ord F := by
    intro F hFS g
    have hFverts : ∀ v ∈ F, v ∈ K.verts := by
      obtain ⟨_, σ, hσ, hFσ⟩ := (hS_mem F).mp hFS
      exact fun v hv => K.mem_verts_iff.mpr ⟨σ, hσ, hFσ hv⟩
    by_cases hex : ∃ q : V × V × V, ordered3 ord F q.1 q.2.1 q.2.2
    · obtain ⟨⟨a, b, c⟩, hFabc⟩ := hex
      have ha : a ∈ K.verts := hFverts a (by rw [hFabc.1]; simp)
      have hb : b ∈ K.verts := hFverts b (by rw [hFabc.1]; simp)
      have hc : c ∈ K.verts := hFverts c (by rw [hFabc.1]; simp)
      have hFg : ordered3 ord (actSet K.act F g) (K.act a g) (K.act b g) (K.act c g) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hFabc.1]; simp [actSet]
        · rw [hord.1 a ha g, hord.1 b hb g]; exact hFabc.2.1
        · rw [hord.1 b hb g, hord.1 c hc g]; exact hFabc.2.2
      rw [faceEta_eq s s' ord hFg, faceEta_eq s s' ord hFabc,
        hs a ha g, hs b hb g, hs c hc g, hs' a ha g, hs' b hb g, hs' c hc g, etaVal_shift]
    · have hex' : ¬ ∃ q : V × V × V, ordered3 ord (actSet K.act F g) q.1 q.2.1 q.2.2 := by
        rintro ⟨⟨a, b, c⟩, hFg⟩
        apply hex
        have hFverts' : ∀ v ∈ actSet K.act F g, v ∈ K.verts := by
          obtain ⟨_, σ, hσ, hFσ⟩ := (hS_mem _).mp (hS_inv F hFS g)
          exact fun v hv => K.mem_verts_iff.mpr ⟨σ, hσ, hFσ hv⟩
        have ha : a ∈ K.verts := hFverts' a (by rw [hFg.1]; simp)
        have hb : b ∈ K.verts := hFverts' b (by rw [hFg.1]; simp)
        have hc : c ∈ K.verts := hFverts' c (by rw [hFg.1]; simp)
        refine ⟨⟨K.act a g⁻¹, K.act b g⁻¹, K.act c g⁻¹⟩, ?_, ?_, ?_⟩
        · have := congrArg (fun t => actSet K.act t g⁻¹) hFg.1
          rw [actSet_mul K.act K.act_mul, mul_inv_cancel, actSet_one K.act K.act_one] at this
          simpa [actSet] using this
        · rw [hord.1 a ha g⁻¹, hord.1 b hb g⁻¹]; exact hFg.2.1
        · rw [hord.1 b hb g⁻¹, hord.1 c hc g⁻¹]; exact hFg.2.2
      simp only [faceEta, hex, hex', ↓reduceDIte]
  rw [Finset.sum_congr rfl fun σ hσR => indep_sign_pointwise K s s' ord hord (K.R_sub hσR)]
  obtain ⟨R_S, hRS_sub, hdc⟩ :=
    orbit_double_count K S hS_ne hS_inv (fun _ F => faceEta s s' ord F)
      (fun _ _ F hFS _ g => hEta_inv F hFS g)
  rw [hdc]
  apply Finset.sum_eq_zero
  intro F0 hF0
  rw [Finset.sum_const, nsmul_eq_mul]
  exact zmod2_even_nsmul (K.even_tri F0 ((hS_mem F0).mp (hRS_sub hF0)).1) _

/-- Helper: pointwise adjacent-swap difference identity on a single 3-simplex `σ`. -/
lemma swap_adj_pointwise {V : Type} [DecidableEq V] (K : GComplex V) (s : V → ZMod 2)
    (ord : V → ℕ) (a : ℕ) (hord : IsValidOrd K ord) {σ : Finset V} (hσ : σ ∈ K.tets) :
    let ord' : V → ℕ := fun v => if ord v = a then a + 1 else if ord v = a + 1 then a else ord v
    let S : Finset (Finset V) := K.tets.biUnion fun τ =>
      τ.powerset.filter fun e => e.card = 2 ∧ e.image ord = {a, a + 1}
    let Φ' : Finset V → Finset V → ZMod 2 := fun τ e =>
      if e.card = 2 ∧ (τ \ e).card = 2 then (∑ x ∈ e, s x) * (∑ y ∈ τ \ e, s y) else 0
    tetTerm s ord' σ + tetTerm s ord σ = ∑ e ∈ σ.powerset.filter (· ∈ S), Φ' σ e := by
  classical
  intro ord' S Φ'
  have hS_mem : ∀ e : Finset V, e ∈ S ↔
      (e.card = 2 ∧ e.image ord = {a, a + 1}) ∧ ∃ τ ∈ K.tets, e ⊆ τ := by
    intro e
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨τ, hτ, h1, h2⟩ => ⟨h2, τ, hτ, h1⟩, fun ⟨h2, τ, hτ, h1⟩ => ⟨τ, hτ, h1, h2⟩⟩
  obtain ⟨v0, v1, v2, v3, hord4⟩ := exists_ordered4 ord (K.tet_card σ hσ) (hord.injOn_tet hσ)
  rcases hord4 with ⟨hσeq, h01, h12, h23⟩
  have hne01 : v0 ≠ v1 := fun h => by rw [h] at h01; omega
  have hne02 : v0 ≠ v2 := fun h => by rw [h] at h01; omega
  have hne03 : v0 ≠ v3 := fun h => by rw [h] at h01; omega
  have hne12 : v1 ≠ v2 := fun h => by rw [h] at h12; omega
  have hne13 : v1 ≠ v3 := fun h => by rw [h] at h12; omega
  have hne23 : v2 ≠ v3 := fun h => by rw [h] at h23; omega
  have hord'_lt : ∀ x y, ord x < ord y → ¬ (ord x = a ∧ ord y = a + 1) → ord' x < ord' y := by
    intro x y hxy hnot
    dsimp only [ord']
    split_ifs <;> omega
  by_cases hp01 : ord v0 = a ∧ ord v1 = a + 1
  · have hord4' : ordered4 ord' σ v1 v0 v2 v3 := by
      refine ⟨by rw [hσeq]; ext x; simp; tauto, ?_, ?_, ?_⟩
      · simp [ord', hp01.1, hp01.2]
      · apply hord'_lt v0 v2 (by omega); intro h; omega
      · apply hord'_lt v2 v3 h23; intro h; omega
    rw [tetTerm_eq s ord' hord4', tetTerm_eq s ord ⟨hσeq, h01, h12, h23⟩]
    have huniq : σ.powerset.filter (· ∈ S) = {{v0, v1}} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powerset, hS_mem, Finset.mem_singleton]
      constructor
      · rintro ⟨heσ, ⟨he2, heimg⟩, _⟩
        have hv0e : v0 ∈ e := by
          have ha : a ∈ e.image ord := by rw [heimg]; simp
          obtain ⟨x, hxe, hxord⟩ := Finset.mem_image.mp ha
          have hxσ : x ∈ σ := heσ hxe
          rw [hσeq] at hxσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
          rcases hxσ with rfl | rfl | rfl | rfl <;> first | exact hxe | omega
        have hv1e : v1 ∈ e := by
          have ha1 : a + 1 ∈ e.image ord := by rw [heimg]; simp
          obtain ⟨x, hxe, hxord⟩ := Finset.mem_image.mp ha1
          have hxσ : x ∈ σ := heσ hxe
          rw [hσeq] at hxσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
          rcases hxσ with rfl | rfl | rfl | rfl <;> first | exact hxe | omega
        exact (Finset.eq_of_subset_of_card_le
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
          (by rw [he2, Finset.card_pair hne01])).symm
      · rintro rfl
        refine ⟨by rw [hσeq]; intro x; simp; tauto, ⟨Finset.card_pair hne01, ?_⟩,
          σ, hσ, by rw [hσeq]; intro x; simp; tauto⟩
        simp [hp01.1, hp01.2]
    rw [huniq, Finset.sum_singleton]
    have hdiff : σ \ {v0, v1} = {v2, v3} := by
      rw [hσeq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp [hne02.symm, hne12.symm, hne03.symm, hne13.symm]
    dsimp only [Φ']
    rw [hdiff, Finset.card_pair hne01, Finset.card_pair hne23, if_pos ⟨rfl, rfl⟩,
      Finset.sum_pair hne01, Finset.sum_pair hne23, add_comm]
    exact zmod2_swap_pos01 (s v0) (s v1) (s v2) (s v3)
  · by_cases hp12 : ord v1 = a ∧ ord v2 = a + 1
    · have hord4' : ordered4 ord' σ v0 v2 v1 v3 := by
        refine ⟨by rw [hσeq]; ext x; simp; tauto, ?_, ?_, ?_⟩
        · dsimp only [ord']; split_ifs <;> omega
        · simp [ord', hp12.1, hp12.2]
        · dsimp only [ord']; split_ifs <;> omega
      rw [tetTerm_eq s ord' hord4', tetTerm_eq s ord ⟨hσeq, h01, h12, h23⟩]
      have huniq : σ.powerset.filter (· ∈ S) = {{v1, v2}} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_powerset, hS_mem, Finset.mem_singleton]
        constructor
        · rintro ⟨heσ, ⟨he2, heimg⟩, _⟩
          have hv1e : v1 ∈ e := by
            have ha : a ∈ e.image ord := by rw [heimg]; simp
            obtain ⟨x, hxe, hxord⟩ := Finset.mem_image.mp ha
            have hxσ : x ∈ σ := heσ hxe
            rw [hσeq] at hxσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
            rcases hxσ with rfl | rfl | rfl | rfl <;> first | exact hxe | omega
          have hv2e : v2 ∈ e := by
            have ha1 : a + 1 ∈ e.image ord := by rw [heimg]; simp
            obtain ⟨x, hxe, hxord⟩ := Finset.mem_image.mp ha1
            have hxσ : x ∈ σ := heσ hxe
            rw [hσeq] at hxσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
            rcases hxσ with rfl | rfl | rfl | rfl <;> first | exact hxe | omega
          exact (Finset.eq_of_subset_of_card_le
            (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [he2, Finset.card_pair hne12])).symm
        · rintro rfl
          refine ⟨by rw [hσeq]; intro x; simp; tauto, ⟨Finset.card_pair hne12, ?_⟩,
            σ, hσ, by rw [hσeq]; intro x; simp; tauto⟩
          simp [hp12.1, hp12.2]
      rw [huniq, Finset.sum_singleton]
      have hdiff : σ \ {v1, v2} = {v0, v3} := by
        rw [hσeq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
        · rintro (rfl | rfl) <;> simp [hne01, hne02, hne13.symm, hne23.symm]
      dsimp only [Φ']
      rw [hdiff, Finset.card_pair hne12, Finset.card_pair hne03, if_pos ⟨rfl, rfl⟩,
        Finset.sum_pair hne12, Finset.sum_pair hne03, add_comm]
      exact zmod2_swap_pos12 (s v1) (s v2) (s v0) (s v3)
    · by_cases hp23 : ord v2 = a ∧ ord v3 = a + 1
      · have hord4' : ordered4 ord' σ v0 v1 v3 v2 := by
          refine ⟨by rw [hσeq]; ext x; simp; tauto, ?_, ?_, ?_⟩
          · dsimp only [ord']; split_ifs <;> omega
          · dsimp only [ord']; split_ifs <;> omega
          · simp [ord', hp23.1, hp23.2]
        rw [tetTerm_eq s ord' hord4', tetTerm_eq s ord ⟨hσeq, h01, h12, h23⟩]
        have huniq : σ.powerset.filter (· ∈ S) = {{v2, v3}} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_powerset, hS_mem, Finset.mem_singleton]
          constructor
          · rintro ⟨heσ, ⟨he2, heimg⟩, _⟩
            have hv2e : v2 ∈ e := by
              have ha : a ∈ e.image ord := by rw [heimg]; simp
              obtain ⟨x, hxe, hxord⟩ := Finset.mem_image.mp ha
              have hxσ : x ∈ σ := heσ hxe
              rw [hσeq] at hxσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
              rcases hxσ with rfl | rfl | rfl | rfl <;> first | exact hxe | omega
            have hv3e : v3 ∈ e := by
              have ha1 : a + 1 ∈ e.image ord := by rw [heimg]; simp
              obtain ⟨x, hxe, hxord⟩ := Finset.mem_image.mp ha1
              have hxσ : x ∈ σ := heσ hxe
              rw [hσeq] at hxσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ
              rcases hxσ with rfl | rfl | rfl | rfl <;> first | exact hxe | omega
            exact (Finset.eq_of_subset_of_card_le
              (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
              (by rw [he2, Finset.card_pair hne23])).symm
          · rintro rfl
            refine ⟨by rw [hσeq]; intro x; simp; tauto, ⟨Finset.card_pair hne23, ?_⟩,
              σ, hσ, by rw [hσeq]; intro x; simp; tauto⟩
            simp [hp23.1, hp23.2]
        rw [huniq, Finset.sum_singleton]
        have hdiff : σ \ {v2, v3} = {v0, v1} := by
          rw [hσeq]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩ <;> simp_all
          · rintro (rfl | rfl) <;> simp [hne02, hne03, hne12, hne13]
        dsimp only [Φ']
        rw [hdiff, Finset.card_pair hne23, Finset.card_pair hne01, if_pos ⟨rfl, rfl⟩,
          Finset.sum_pair hne23, Finset.sum_pair hne01, add_comm]
        exact zmod2_swap_pos23 (s v2) (s v3) (s v0) (s v1)
      · have hord4' : ordered4 ord' σ v0 v1 v2 v3 :=
          ⟨hσeq, hord'_lt v0 v1 h01 hp01, hord'_lt v1 v2 h12 hp12, hord'_lt v2 v3 h23 hp23⟩
        rw [tetTerm_eq s ord' hord4', tetTerm_eq s ord ⟨hσeq, h01, h12, h23⟩, zmod2_add_self]
        have hempty : σ.powerset.filter (· ∈ S) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [Finset.mem_filter, Finset.mem_powerset, hS_mem] at he
          obtain ⟨heσ, ⟨_, heimg⟩, _⟩ := he
          have ha : a ∈ e.image ord := by rw [heimg]; simp
          have ha1 : a + 1 ∈ e.image ord := by rw [heimg]; simp
          obtain ⟨x, hxe, hxord⟩ := Finset.mem_image.mp ha
          obtain ⟨y, hye, hyord⟩ := Finset.mem_image.mp ha1
          have hxσ : x ∈ σ := heσ hxe
          have hyσ : y ∈ σ := heσ hye
          rw [hσeq] at hxσ hyσ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxσ hyσ
          rcases hxσ with rfl | rfl | rfl | rfl <;> rcases hyσ with rfl | rfl | rfl | rfl <;>
            first | exact hp01 ⟨hxord, hyord⟩ | exact hp12 ⟨hxord, hyord⟩ |
              exact hp23 ⟨hxord, hyord⟩ | omega
        rw [hempty, Finset.sum_empty]

/-- **Theorem B (Step 1 — Adjacent Swap)**: Swapping two adjacent values `a` and `a + 1` in a
valid orbit ordering `ord` does not change `mod2Inv K s ord`. -/
lemma mod2Inv_swap_adj {V : Type} [DecidableEq V] (K : GComplex V) {s : V → ZMod 2} {ord : V → ℕ}
    (hs : IsEquivSign K s) (hord : IsValidOrd K ord) (a : ℕ) :
    mod2Inv K s (fun v => if ord v = a then a + 1 else if ord v = a + 1 then a else ord v) =
    mod2Inv K s ord := by
  classical
  rw [zmod2_eq_iff]
  unfold mod2Inv
  rw [← Finset.sum_add_distrib]
  let S : Finset (Finset V) := K.tets.biUnion fun σ =>
    σ.powerset.filter fun e => e.card = 2 ∧ e.image ord = {a, a + 1}
  have hS_mem : ∀ e : Finset V, e ∈ S ↔
      (e.card = 2 ∧ e.image ord = {a, a + 1}) ∧ ∃ σ ∈ K.tets, e ⊆ σ := by
    intro e
    simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨σ, hσ, h1, h2⟩ => ⟨h2, σ, hσ, h1⟩, fun ⟨h2, σ, hσ, h1⟩ => ⟨σ, hσ, h1, h2⟩⟩
  have hS_ne : ∀ e ∈ S, e.Nonempty := fun e he =>
    Finset.card_pos.mp (by rw [(hS_mem e).mp he |>.1.1]; norm_num)
  have hS_inv : ∀ e ∈ S, ∀ g : Q16, actSet K.act e g ∈ S := by
    intro e he g
    obtain ⟨⟨hcard, himg⟩, σ, hσ, heσ⟩ := (hS_mem e).mp he
    rw [hS_mem]
    refine ⟨⟨by rw [actSet_card K.act K.act_one K.act_mul, hcard], ?_⟩,
      actSet K.act σ g, K.tet_act σ hσ g, actSet_subset K.act heσ g⟩
    rw [← himg]
    ext n
    simp only [actSet, Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (hord.1 v (K.mem_verts_iff.mpr ⟨σ, hσ, heσ hv⟩) g).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨K.act v g, ⟨v, hv, rfl⟩, hord.1 v (K.mem_verts_iff.mpr ⟨σ, hσ, heσ hv⟩) g⟩
  let Φ' : Finset V → Finset V → ZMod 2 := fun σ e =>
    if e.card = 2 ∧ (σ \ e).card = 2 then (∑ x ∈ e, s x) * (∑ y ∈ σ \ e, s y) else 0
  have hsum_even_inv : ∀ t : Finset V, (∀ v ∈ t, v ∈ K.verts) → Even t.card → ∀ g : Q16,
      ∑ x ∈ actSet K.act t g, s x = ∑ x ∈ t, s x := by
    intro t htverts ht g
    rw [actSet, Finset.sum_image (fun u _ v _ h => act_inj K.act K.act_one K.act_mul g h)]
    calc ∑ x ∈ t, s (K.act x g)
        = ∑ x ∈ t, (s x + g.chi) := Finset.sum_congr rfl fun x hx => hs x (htverts x hx) g
      _ = ∑ x ∈ t, s x + ∑ _x ∈ t, g.chi := Finset.sum_add_distrib
      _ = ∑ x ∈ t, s x := by rw [Finset.sum_const, nsmul_eq_mul, zmod2_even_nsmul ht, add_zero]
  have hΦ'_inv : ∀ σ ∈ K.tets, ∀ e ∈ S, e ⊆ σ → ∀ g,
      Φ' (actSet K.act σ g) (actSet K.act e g) = Φ' σ e := by
    intro σ hσ e _ heσ g
    dsimp only [Φ']
    rw [← actSet_sdiff K.act K.act_one K.act_mul,
      actSet_card K.act K.act_one K.act_mul, actSet_card K.act K.act_one K.act_mul]
    split_ifs with h
    · have hev : ∀ v ∈ e, v ∈ K.verts := fun v hv => K.mem_verts_iff.mpr ⟨σ, hσ, heσ hv⟩
      have hdv : ∀ v ∈ σ \ e, v ∈ K.verts := fun v hv =>
        K.mem_verts_iff.mpr ⟨σ, hσ, (Finset.mem_sdiff.mp hv).1⟩
      rw [hsum_even_inv e hev ⟨1, by omega⟩ g, hsum_even_inv (σ \ e) hdv ⟨1, by omega⟩ g]
    · rfl
  rw [Finset.sum_congr rfl fun σ hσR => swap_adj_pointwise K s ord a hord (K.R_sub hσR)]
  obtain ⟨R_S, hRS_sub, hdc⟩ := orbit_double_count K S hS_ne hS_inv Φ' hΦ'_inv
  rw [hdc]
  apply Finset.sum_eq_zero
  intro e0 he0R
  have he0S : e0 ∈ S := hRS_sub he0R
  have he02 : e0.card = 2 := ((hS_mem e0).mp he0S).1.1
  have hinner : ∑ τ ∈ K.tets.filter (e0 ⊆ ·), Φ' τ e0 =
      (∑ x ∈ e0, s x) * ∑ τ ∈ K.tets.filter (e0 ⊆ ·), ∑ y ∈ τ \ e0, s y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [Finset.mem_filter] at hτ
    have hd2 : (τ \ e0).card = 2 := by rw [Finset.card_sdiff_of_subset hτ.2, K.tet_card τ hτ.1, he02]
    simp only [Φ', he02, hd2, and_self, ↓reduceIte]
  rw [hinner]
  suffices hzero : ∑ τ ∈ K.tets.filter (e0 ⊆ ·), ∑ y ∈ τ \ e0, s y = 0 by
    rw [hzero, mul_zero]
  have hswap : ∑ τ ∈ K.tets.filter (e0 ⊆ ·), ∑ y ∈ τ \ e0, s y =
      ∑ y ∈ K.verts \ e0, (K.tets.filter (insert y e0 ⊆ ·)).card • s y := by
    have h1 : ∀ τ ∈ K.tets.filter (e0 ⊆ ·),
        ∑ y ∈ τ \ e0, s y = ∑ y ∈ K.verts \ e0, if y ∈ τ then s y else 0 := by
      intro τ hτ
      rw [Finset.mem_filter] at hτ
      rw [← Finset.sum_filter]
      congr 1
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_filter, K.mem_verts_iff]
      exact ⟨fun ⟨hyτ, hye⟩ => ⟨⟨⟨τ, hτ.1, hyτ⟩, hye⟩, hyτ⟩, fun ⟨⟨_, hye⟩, hyτ⟩ => ⟨hyτ, hye⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mem_sdiff] at hy
    rw [← Finset.sum_filter, Finset.sum_const]
    congr 2
    ext τ
    simp only [Finset.mem_filter, Finset.insert_subset_iff]
    tauto
  rw [hswap]
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.mem_sdiff] at hy
  rw [nsmul_eq_mul]
  have hcard3 : (insert y e0).card = 3 := by rw [Finset.card_insert_of_notMem hy.2, he02]
  exact zmod2_even_nsmul (K.even_tri (insert y e0) hcard3) (s y)

/-- Helper: rank-compression of any finite set `A : Finset ℕ` maps `A` onto `Finset.range A.card`. -/
lemma image_rank_eq_range (A : Finset ℕ) :
    A.image (fun x => (A.filter (· < x)).card) = Finset.range A.card := by
  have hsub : A.image (fun x => (A.filter (· < x)).card) ⊆ Finset.range A.card := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    rw [Finset.mem_range]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ A)]
    exact ⟨x, hx, by simp⟩
  have hinj : Set.InjOn (fun x => (A.filter (· < x)).card) (A : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (A.filter (· < x)).card < (A.filter (· < y)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, by simp⟩
        · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩
      omega
    · have : (A.filter (· < y)).card < (A.filter (· < x)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨hy, hgt⟩, by simp⟩
        · intro z hz; rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩
      omega
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injOn hinj, Finset.card_range])

/-- **Theorem B**: `mod2Inv K s ord` is independent of the choice of valid orbit ordering `ord`. -/
theorem mod2Inv_indep_ord {V : Type} [DecidableEq V] (K : GComplex V) {s : V → ZMod 2}
    {ord₁ ord₂ : V → ℕ} (hs : IsEquivSign K s) (h1 : IsValidOrd K ord₁) (h2 : IsValidOrd K ord₂) :
    mod2Inv K s ord₁ = mod2Inv K s ord₂ := by
  classical
  let compress (ord : V → ℕ) (v : V) : ℕ :=
    ((K.verts.image ord).filter (· < ord v)).card
  have hcomp_lt : ∀ (ord : V → ℕ), ∀ u ∈ K.verts, ∀ v ∈ K.verts,
      ord u < ord v → compress ord u < compress ord v := by
    intro ord u hu v hv hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨ord u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu, hlt⟩, by simp⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hlt⟩
  have hcomp_valid : ∀ (ord : V → ℕ), IsValidOrd K ord → IsValidOrd K (compress ord) := by
    intro ord hord
    refine ⟨fun v hv g => by simp [compress, hord.1 v hv g], fun u hu v hv heq => ?_⟩
    by_contra hno
    have hne : ord u ≠ ord v := fun h => hno (hord.2 u hu v hv h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (ne_of_lt (hcomp_lt ord u hu v hv hlt))
    · exact absurd heq (ne_of_gt (hcomp_lt ord v hv u hu hgt))
  have hcomp_inv : ∀ (ord : V → ℕ), IsValidOrd K ord →
      mod2Inv K s (compress ord) = mod2Inv K s ord := by
    intro ord hord
    apply Finset.sum_congr rfl
    intro σ hσR
    have hσ := K.R_sub hσR
    obtain ⟨v0, v1, v2, v3, hord4⟩ := exists_ordered4 ord (K.tet_card σ hσ) (hord.injOn_tet hσ)
    have hmem : ∀ x ∈ σ, x ∈ K.verts := fun x hx => K.mem_verts_iff.mpr ⟨σ, hσ, hx⟩
    have hv0 : v0 ∈ K.verts := hmem v0 (by rw [hord4.1]; simp)
    have hv1 : v1 ∈ K.verts := hmem v1 (by rw [hord4.1]; simp)
    have hv2 : v2 ∈ K.verts := hmem v2 (by rw [hord4.1]; simp)
    have hv3 : v3 ∈ K.verts := hmem v3 (by rw [hord4.1]; simp)
    have hord4' : ordered4 (compress ord) σ v0 v1 v2 v3 :=
      ⟨hord4.1, hcomp_lt ord v0 hv0 v1 hv1 hord4.2.1,
        hcomp_lt ord v1 hv1 v2 hv2 hord4.2.2.1, hcomp_lt ord v2 hv2 v3 hv3 hord4.2.2.2⟩
    rw [tetTerm_eq s (compress ord) hord4', tetTerm_eq s ord hord4]
  rw [← hcomp_inv ord₁ h1, ← hcomp_inv ord₂ h2]
  set r₁ := compress ord₁
  set r₂ := compress ord₂
  set M := (K.verts.image ord₁).card
  have hr₁ : IsValidOrd K r₁ := hcomp_valid ord₁ h1
  have hr₂ : IsValidOrd K r₂ := hcomp_valid ord₂ h2
  have hr₁_img : K.verts.image r₁ = Finset.range M := by
    have hcomp_eq : K.verts.image r₁ =
        (K.verts.image ord₁).image (fun x => ((K.verts.image ord₁).filter (· < x)).card) := by
      rw [Finset.image_image]; rfl
    rw [hcomp_eq]
    exact image_rank_eq_range (K.verts.image ord₁)
  have hind : ∀ N : ℕ, ∀ r : V → ℕ, IsValidOrd K r → K.verts.image r = Finset.range M →
      ((K.verts ×ˢ K.verts).filter fun p => r p.1 < r p.2 ∧ r₂ p.2 < r₂ p.1).card ≤ N →
      mod2Inv K s r = mod2Inv K s r₂ := by
    intro N
    induction N with
    | zero =>
      intro r hr _ hcard0
      have hempty : (K.verts ×ˢ K.verts).filter (fun p => r p.1 < r p.2 ∧ r₂ p.2 < r₂ p.1) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
      apply Finset.sum_congr rfl
      intro σ hσR
      have hσ := K.R_sub hσR
      obtain ⟨v0, v1, v2, v3, hord4⟩ := exists_ordered4 r (K.tet_card σ hσ) (hr.injOn_tet hσ)
      have hmem : ∀ x ∈ σ, x ∈ K.verts := fun x hx => K.mem_verts_iff.mpr ⟨σ, hσ, hx⟩
      have hlt2 : ∀ x ∈ σ, ∀ y ∈ σ, r x < r y → r₂ x < r₂ y := by
        intro x hx y hy hxy
        have hnot : ¬ r₂ y < r₂ x := by
          intro hrev
          have : (x, y) ∈ (K.verts ×ˢ K.verts).filter
              (fun p => r p.1 < r p.2 ∧ r₂ p.2 < r₂ p.1) := by
            simp [hmem x hx, hmem y hy, hxy, hrev]
          rw [hempty] at this
          exact Finset.notMem_empty _ this
        have hne : r₂ x ≠ r₂ y := fun h => by
          obtain ⟨g, hg⟩ := hr₂.2 x (hmem x hx) y (hmem y hy) h
          have : r x = r y := by rw [← hg, hr.1 x (hmem x hx) g]
          omega
        omega
      have hv0 : v0 ∈ σ := by rw [hord4.1]; simp
      have hv1 : v1 ∈ σ := by rw [hord4.1]; simp
      have hv2 : v2 ∈ σ := by rw [hord4.1]; simp
      have hv3 : v3 ∈ σ := by rw [hord4.1]; simp
      have hord4' : ordered4 r₂ σ v0 v1 v2 v3 :=
        ⟨hord4.1, hlt2 v0 hv0 v1 hv1 hord4.2.1,
          hlt2 v1 hv1 v2 hv2 hord4.2.2.1, hlt2 v2 hv2 v3 hv3 hord4.2.2.2⟩
      rw [tetTerm_eq s r hord4, tetTerm_eq s r₂ hord4']
    | succ N ih =>
      intro r hr hcont hcard
      let invs := (K.verts ×ˢ K.verts).filter fun p => r p.1 < r p.2 ∧ r₂ p.2 < r₂ p.1
      by_cases h0 : invs.card = 0
      · exact ih r hr hcont (by dsimp only [invs] at h0; omega)
      · have hne : invs.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨⟨u, v⟩, huv, hmin⟩ :=
          Finset.exists_min_image invs (fun p => r p.2 - r p.1) hne
        simp only [invs, Finset.mem_filter, Finset.mem_product] at huv
        obtain ⟨⟨hu, hv⟩, hruv, hr2vu⟩ := huv
        have hadj : r v = r u + 1 := by
          by_contra hne1
          have hltM : r u + 1 < M := by
            have hvM : r v < M := Finset.mem_range.mp (hcont ▸ Finset.mem_image_of_mem _ hv)
            omega
          have hw_ex : r u + 1 ∈ K.verts.image r := by rw [hcont]; exact Finset.mem_range.mpr hltM
          obtain ⟨w, hw, hrw⟩ := Finset.mem_image.mp hw_ex
          have hne_uw : r₂ w ≠ r₂ u := fun h => by
            obtain ⟨g, hg⟩ := hr₂.2 w hw u hu h
            have : r w = r u := by rw [← hg, hr.1 w hw g]
            omega
          rcases lt_or_gt_of_ne hne_uw with hw_lt | hu_lt
          · have hmem : (u, w) ∈ invs := by simp [invs, hu, hw, hrw, hw_lt]
            have hle := hmin (u, w) hmem
            dsimp only at hle
            omega
          · have hmem : (w, v) ∈ invs := by simp [invs, hw, hv, hrw, lt_trans hr2vu hu_lt]; omega
            have hle := hmin (w, v) hmem
            dsimp only at hle
            omega
        set a := r u
        let r' : V → ℕ := fun x => if r x = a then a + 1 else if r x = a + 1 then a else r x
        have hr'_valid : IsValidOrd K r' := by
          refine ⟨fun x hx g => by simp [r', hr.1 x hx g], fun x hx y hy hxy => ?_⟩
          apply hr.2 x hx y hy
          dsimp only [r'] at hxy
          split_ifs at hxy <;> omega
        have hr'_cont : K.verts.image r' = Finset.range M := by
          have ha1M : a + 1 < M := by
            have := Finset.mem_range.mp (hcont ▸ Finset.mem_image_of_mem _ hv)
            omega
          ext n
          simp only [Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxM : r x < M := Finset.mem_range.mp (hcont ▸ Finset.mem_image_of_mem _ hx)
            dsimp only [r']; split_ifs <;> omega
          · intro hn
            by_cases hna : n = a
            · exact ⟨v, hv, by simp [r', hadj, hna]⟩
            · by_cases hna1 : n = a + 1
              · exact ⟨u, hu, by simp [r', a, hna1]⟩
              · have hex : n ∈ K.verts.image r := by rw [hcont]; exact Finset.mem_range.mpr hn
                obtain ⟨x, hx, hrx⟩ := Finset.mem_image.mp hex
                exact ⟨x, hx, by simp [r', hrx, hna, hna1]⟩
        let invs' := (K.verts ×ˢ K.verts).filter fun p => r' p.1 < r' p.2 ∧ r₂ p.2 < r₂ p.1
        have hssub : invs' ⊂ invs := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(u, v), by simp [invs, hu, hv, hr2vu, show r u < r v from hruv], ?_⟩
            simp [invs', r', a, hadj]
          · intro ⟨x, y⟩ hxy
            simp only [invs', invs, Finset.mem_filter, Finset.mem_product] at hxy ⊢
            obtain ⟨⟨hx, hy⟩, hr'xy, hr2yx⟩ := hxy
            refine ⟨⟨hx, hy⟩, ?_, hr2yx⟩
            by_contra hnot
            have hrxy : r y ≤ r x := not_lt.mp hnot
            dsimp only [r'] at hr'xy
            have hcase : r x = a + 1 ∧ r y = a := by split_ifs at hr'xy <;> omega
            obtain ⟨gx, hgx⟩ := hr.2 x hx v hv (by omega)
            obtain ⟨gy, hgy⟩ := hr.2 y hy u hu hcase.2
            have hr2x : r₂ x = r₂ v := by rw [← hgx, hr₂.1 x hx gx]
            have hr2y : r₂ y = r₂ u := by rw [← hgy, hr₂.1 y hy gy]
            omega
        have hlt_card : invs'.card < invs.card := Finset.card_lt_card hssub
        rw [← mod2Inv_swap_adj K hs hr a]
        exact ih r' hr'_valid hr'_cont (by dsimp only [invs, invs'] at hlt_card; omega)
  exact hind _ r₁ hr₁ hr₁_img le_rfl

/-- Maximal flags of nonempty subsets inside a 4-element simplex `σ`. -/
def flagsOf {V : Type*} [DecidableEq V] (σ : Finset V) : Finset (Finset (Finset V)) :=
  σ.powerset.powerset.filter fun T =>
    T.card = 4 ∧
    (∀ τ ∈ T, τ.Nonempty) ∧
    (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, τ₁ ⊆ τ₂ ∨ τ₂ ⊆ τ₁)

lemma mem_flagsOf_raw {V : Type*} [DecidableEq V] {σ : Finset V} {T : Finset (Finset V)} :
    T ∈ flagsOf σ ↔
      (∀ τ ∈ T, τ ⊆ σ) ∧ T.card = 4 ∧ (∀ τ ∈ T, τ.Nonempty) ∧
        (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, τ₁ ⊆ τ₂ ∨ τ₂ ⊆ τ₁) := by
  simp only [flagsOf, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]

lemma mem_flagsOf_iff {V : Type*} [DecidableEq V] {σ : Finset V} (hσ : σ.card = 4)
    {T : Finset (Finset V)} :
    T ∈ flagsOf σ ↔
      ∃ τ0 τ1 τ2, T = {τ0, τ1, τ2, σ} ∧ τ0.card = 1 ∧ τ1.card = 2 ∧ τ2.card = 3 ∧
        τ0 ⊆ τ1 ∧ τ1 ⊆ τ2 ∧ τ2 ⊆ σ := by
  constructor
  · intro hT
    simp only [flagsOf, Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTsub, hTcard, hTne, hTchain⟩ := hT
    have hcard_inj : Set.InjOn Finset.card (T : Set (Finset V)) := by
      intro a ha b hb hab
      rcases hTchain a ha b hb with h | h
      · exact Finset.eq_of_subset_of_card_le h (le_of_eq hab.symm)
      · exact (Finset.eq_of_subset_of_card_le h (le_of_eq hab)).symm
    have himg_sub : T.image Finset.card ⊆ ({1, 2, 3, 4} : Finset ℕ) := by
      intro n hn
      obtain ⟨τ, hτT, rfl⟩ := Finset.mem_image.mp hn
      have h1 : 1 ≤ τ.card := (hTne τ hτT).card_pos
      have h4 : τ.card ≤ 4 := by
        rw [← hσ]; exact Finset.card_le_card (Finset.mem_powerset.mp (hTsub hτT))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have himg_eq : T.image Finset.card = {1, 2, 3, 4} :=
      Finset.eq_of_subset_of_card_le himg_sub
        (by rw [Finset.card_image_of_injOn hcard_inj, hTcard]; decide)
    have hex : ∀ n ∈ ({1, 2, 3, 4} : Finset ℕ), ∃ τ ∈ T, τ.card = n := fun n hn => by
      rw [← himg_eq] at hn; exact Finset.mem_image.mp hn
    obtain ⟨τ0, hτ0T, hτ0c⟩ := hex 1 (by simp)
    obtain ⟨τ1, hτ1T, hτ1c⟩ := hex 2 (by simp)
    obtain ⟨τ2, hτ2T, hτ2c⟩ := hex 3 (by simp)
    obtain ⟨τ3, hτ3T, hτ3c⟩ := hex 4 (by simp)
    have hτ3_eq : τ3 = σ :=
      Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp (hTsub hτ3T)) (by omega)
    subst hτ3_eq
    have h01 : τ0 ⊆ τ1 := by
      rcases hTchain τ0 hτ0T τ1 hτ1T with h | h
      · exact h
      · have := Finset.card_le_card h; omega
    have h12 : τ1 ⊆ τ2 := by
      rcases hTchain τ1 hτ1T τ2 hτ2T with h | h
      · exact h
      · have := Finset.card_le_card h; omega
    have h23 : τ2 ⊆ τ3 := Finset.mem_powerset.mp (hTsub hτ2T)
    have hne01 : τ0 ≠ τ1 := fun h => by rw [h] at hτ0c; omega
    have hne02 : τ0 ≠ τ2 := fun h => by rw [h] at hτ0c; omega
    have hne03 : τ0 ≠ τ3 := fun h => by rw [h] at hτ0c; omega
    have hne12 : τ1 ≠ τ2 := fun h => by rw [h] at hτ1c; omega
    have hne13 : τ1 ≠ τ3 := fun h => by rw [h] at hτ1c; omega
    have hne23 : τ2 ≠ τ3 := fun h => by rw [h] at hτ2c; omega
    have hsub4 : ({τ0, τ1, τ2, τ3} : Finset (Finset V)) ⊆ T := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({τ0, τ1, τ2, τ3} : Finset (Finset V)).card = 4 := by
      simp [hne01, hne02, hne03, hne12, hne13, hne23]
    refine ⟨τ0, τ1, τ2, (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm,
      hτ0c, hτ1c, hτ2c, h01, h12, h23⟩
  · rintro ⟨τ0, τ1, τ2, rfl, h0c, h1c, h2c, h01, h12, h23⟩
    have hne01 : τ0 ≠ τ1 := fun h => by rw [h] at h0c; omega
    have hne02 : τ0 ≠ τ2 := fun h => by rw [h] at h0c; omega
    have hne03 : τ0 ≠ σ := fun h => by rw [h] at h0c; omega
    have hne12 : τ1 ≠ τ2 := fun h => by rw [h] at h1c; omega
    have hne13 : τ1 ≠ σ := fun h => by rw [h] at h1c; omega
    have hne23 : τ2 ≠ σ := fun h => by rw [h] at h2c; omega
    simp only [flagsOf, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, by simp [hne01, hne02, hne03, hne12, hne13, hne23], ?_, ?_⟩
    · intro τ hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rw [Finset.mem_powerset]
      rcases hτ with rfl | rfl | rfl | rfl
      · exact h01.trans (h12.trans h23)
      · exact h12.trans h23
      · exact h23
      · exact Subset.rfl
    · intro τ hτ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl | rfl <;> exact Finset.card_pos.mp (by omega)
    · intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first
        | exact Or.inl Subset.rfl
        | exact Or.inl h01
        | exact Or.inr h01
        | exact Or.inl h12
        | exact Or.inr h12
        | exact Or.inl h23
        | exact Or.inr h23
        | exact Or.inl (h01.trans h12)
        | exact Or.inr (h01.trans h12)
        | exact Or.inl (h12.trans h23)
        | exact Or.inr (h12.trans h23)
        | exact Or.inl (h01.trans (h12.trans h23))
        | exact Or.inr (h01.trans (h12.trans h23))

lemma flagsOf_unique_top {V : Type*} [DecidableEq V] {σ₁ σ₂ : Finset V}
    (h1 : σ₁.card = 4) (h2 : σ₂.card = 4) {T : Finset (Finset V)}
    (hT1 : T ∈ flagsOf σ₁) (hT2 : T ∈ flagsOf σ₂) : σ₁ = σ₂ := by
  obtain ⟨τ0, τ1, τ2, hTeq1, h0c, h1c, h2c, _⟩ := (mem_flagsOf_iff h1).mp hT1
  obtain ⟨μ0, μ1, μ2, hTeq2, m0c, m1c, m2c, _⟩ := (mem_flagsOf_iff h2).mp hT2
  have hmem : σ₁ ∈ ({μ0, μ1, μ2, σ₂} : Finset (Finset V)) := by
    rw [← hTeq2, hTeq1]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · rfl

lemma flagsOf_act {V : Type*} [DecidableEq V] (act : V → Q16 → V) (h1 : ∀ v, act v 1 = v)
    (hmul : ∀ v g h, act (act v g) h = act v (g * h)) {σ : Finset V} (hσ : σ.card = 4) (g : Q16) :
    flagsOf (actSet act σ g) = (flagsOf σ).image (fun T => actSet (actSet act) T g) := by
  have hσg : (actSet act σ g).card = 4 := by rw [actSet_card act h1 hmul, hσ]
  ext T
  simp only [Finset.mem_image]
  constructor
  · intro hT
    obtain ⟨τ0, τ1, τ2, rfl, h0c, h1c, h2c, h01, h12, h23⟩ := (mem_flagsOf_iff hσg).mp hT
    let T' : Finset (Finset V) := {actSet act τ0 g⁻¹, actSet act τ1 g⁻¹, actSet act τ2 g⁻¹, σ}
    refine ⟨T', (mem_flagsOf_iff hσ).mpr ⟨actSet act τ0 g⁻¹, actSet act τ1 g⁻¹, actSet act τ2 g⁻¹,
      rfl, by rw [actSet_card act h1 hmul, h0c], by rw [actSet_card act h1 hmul, h1c],
      by rw [actSet_card act h1 hmul, h2c], actSet_subset act h01 g⁻¹, actSet_subset act h12 g⁻¹,
      ?_⟩, ?_⟩
    · have := actSet_subset act h23 g⁻¹
      rwa [actSet_mul act hmul, mul_inv_cancel, actSet_one act h1] at this
    · simp only [T', actSet, Finset.image_insert, Finset.image_singleton]
      have ha : ∀ t : Finset V, (t.image (fun v => act v g⁻¹)).image (fun v => act v g) = t :=
        fun t => by
          change actSet act (actSet act t g⁻¹) g = t
          rw [actSet_mul act hmul, inv_mul_cancel, actSet_one act h1]
      rw [ha τ0, ha τ1, ha τ2]
  · rintro ⟨T', hT', rfl⟩
    obtain ⟨τ0, τ1, τ2, rfl, h0c, h1c, h2c, h01, h12, h23⟩ := (mem_flagsOf_iff hσ).mp hT'
    rw [mem_flagsOf_iff hσg]
    refine ⟨actSet act τ0 g, actSet act τ1 g, actSet act τ2 g, ?_,
      by rw [actSet_card act h1 hmul, h0c], by rw [actSet_card act h1 hmul, h1c],
      by rw [actSet_card act h1 hmul, h2c], actSet_subset act h01 g, actSet_subset act h12 g,
      actSet_subset act h23 g⟩
    simp [actSet]

lemma flagsOf_even_tri_case1 {V : Type*} [DecidableEq V] (tets : Finset (Finset V))
    (hcard : ∀ σ ∈ tets, σ.card = 4) {σ0 μ1 μ2 : Finset V}
    (hσ0 : σ0 ∈ tets) (hμ1c : μ1.card = 2) (hμ2c : μ2.card = 3)
    (hμ12 : μ1 ⊆ μ2) (hμ23 : μ2 ⊆ σ0) :
    let F : Finset (Finset V) := {μ1, μ2, σ0}
    Even ((tets.biUnion flagsOf).filter (F ⊆ ·)).card := by
  intro F
  have hbij : (tets.biUnion flagsOf).filter (F ⊆ ·) =
      μ1.image (fun x => insert ({x} : Finset V) F) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨σ, hσ, hTσ⟩, hFT⟩
      have hσ0T : σ0 ∈ T := hFT (by simp [F])
      obtain ⟨τ0, τ1, τ2, hTeq, h0c, h1c, h2c, h01, _, _⟩ :=
        (mem_flagsOf_iff (hcard σ hσ)).mp hTσ
      have hσeq : σ = σ0 := by
        rw [hTeq] at hσ0T; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ0T
        have hσ0c := hcard σ0 hσ0
        rcases hσ0T with rfl | rfl | rfl | rfl <;> first | rfl | omega
      subst hσeq
      have hτ1eq : τ1 = μ1 := by
        have h : μ1 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      have hτ2eq : τ2 = μ2 := by
        have h : μ2 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h0c
      refine ⟨x, h01 (by rw [hx]; simp) |> (hτ1eq ▸ ·), ?_⟩
      rw [hTeq, hτ1eq, hτ2eq, hx]
    · rintro ⟨x, hxμ1, rfl⟩
      refine ⟨⟨σ0, hσ0, (mem_flagsOf_iff (hcard σ0 hσ0)).mpr
        ⟨{x}, μ1, μ2, rfl, Finset.card_singleton x, hμ1c, hμ2c,
          Finset.singleton_subset_iff.mpr hxμ1, hμ12, hμ23⟩⟩, Finset.subset_insert _ _⟩
  rw [hbij, Finset.card_image_of_injective]
  · rw [hμ1c]; exact ⟨1, rfl⟩
  · intro x y hxy
    dsimp only at hxy
    have hxmem : ({x} : Finset V) ∈ insert ({y} : Finset V) F := by rw [← hxy]; simp
    rw [Finset.mem_insert] at hxmem
    rcases hxmem with h | h
    · exact Finset.singleton_injective h
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at h
      have hσ0c := hcard σ0 hσ0
      have h1c : ({x} : Finset V).card = 1 := Finset.card_singleton x
      rcases h with h | h | h <;> rw [h] at h1c <;> omega

lemma flagsOf_even_tri_case2 {V : Type*} [DecidableEq V] (tets : Finset (Finset V))
    (hcard : ∀ σ ∈ tets, σ.card = 4) {σ0 μ0 μ2 : Finset V}
    (hσ0 : σ0 ∈ tets) (hμ0c : μ0.card = 1) (hμ2c : μ2.card = 3)
    (hμ02 : μ0 ⊆ μ2) (hμ23 : μ2 ⊆ σ0) :
    let F : Finset (Finset V) := {μ0, μ2, σ0}
    Even ((tets.biUnion flagsOf).filter (F ⊆ ·)).card := by
  intro F
  have hbij : (tets.biUnion flagsOf).filter (F ⊆ ·) =
      (μ2 \ μ0).image (fun x => insert (insert x μ0) F) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨σ, hσ, hTσ⟩, hFT⟩
      have hσ0T : σ0 ∈ T := hFT (by simp [F])
      obtain ⟨τ0, τ1, τ2, hTeq, h0c, h1c, h2c, h01, h12, _⟩ :=
        (mem_flagsOf_iff (hcard σ hσ)).mp hTσ
      have hσeq : σ = σ0 := by
        rw [hTeq] at hσ0T; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ0T
        have hσ0c := hcard σ0 hσ0
        rcases hσ0T with rfl | rfl | rfl | rfl <;> first | rfl | omega
      subst hσeq
      have hτ0eq : τ0 = μ0 := by
        have h : μ0 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      have hτ2eq : τ2 = μ2 := by
        have h : μ2 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      have hdiff : (τ1 \ μ0).card = 1 := by
        rw [Finset.card_sdiff_of_subset (hτ0eq ▸ h01), h1c, hμ0c]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
      have hxm : x ∈ τ1 \ μ0 := by rw [hx]; simp
      rw [Finset.mem_sdiff] at hxm
      have hτ1eq : τ1 = insert x μ0 := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rw [Finset.mem_insert]
          by_cases hym : y ∈ μ0
          · exact Or.inr hym
          · left; have : y ∈ τ1 \ μ0 := Finset.mem_sdiff.mpr ⟨hy, hym⟩
            rw [hx, Finset.mem_singleton] at this; exact this
        · rw [Finset.card_insert_of_notMem hxm.2, hμ0c, h1c]
      refine ⟨x, ⟨hτ2eq ▸ h12 hxm.1, hxm.2⟩, ?_⟩
      rw [hTeq, hτ0eq, hτ1eq, hτ2eq]
      ext y; simp only [F, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rintro ⟨x, ⟨hx2, hx0⟩, rfl⟩
      refine ⟨⟨σ0, hσ0, (mem_flagsOf_iff (hcard σ0 hσ0)).mpr
        ⟨μ0, insert x μ0, μ2, by ext y; simp only [F, Finset.mem_insert, Finset.mem_singleton]; tauto,
          hμ0c, by rw [Finset.card_insert_of_notMem hx0, hμ0c], hμ2c,
          Finset.subset_insert _ _, Finset.insert_subset_iff.mpr ⟨hx2, hμ02⟩,
          hμ23⟩⟩, Finset.subset_insert _ _⟩
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff_of_subset hμ02, hμ2c, hμ0c]; exact ⟨1, rfl⟩
  · intro x hx y hy hxy
    dsimp only at hxy
    rw [Finset.mem_coe, Finset.mem_sdiff] at hx hy
    have hmem : insert x μ0 ∈ insert (insert y μ0) F := by rw [← hxy]; simp
    rw [Finset.mem_insert] at hmem
    rcases hmem with h | h
    · have hxins : x ∈ insert y μ0 := by rw [← h]; simp
      rw [Finset.mem_insert] at hxins
      exact hxins.resolve_right hx.2
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at h
      have hσ0c := hcard σ0 hσ0
      have h2c : (insert x μ0).card = 2 := by rw [Finset.card_insert_of_notMem hx.2, hμ0c]
      rcases h with h | h | h <;> rw [h] at h2c <;> omega

lemma flagsOf_even_tri_case3 {V : Type*} [DecidableEq V] (tets : Finset (Finset V))
    (hcard : ∀ σ ∈ tets, σ.card = 4) {σ0 μ0 μ1 : Finset V}
    (hσ0 : σ0 ∈ tets) (hμ0c : μ0.card = 1) (hμ1c : μ1.card = 2)
    (hμ01 : μ0 ⊆ μ1) (hμ13 : μ1 ⊆ σ0) :
    let F : Finset (Finset V) := {μ0, μ1, σ0}
    Even ((tets.biUnion flagsOf).filter (F ⊆ ·)).card := by
  intro F
  have hbij : (tets.biUnion flagsOf).filter (F ⊆ ·) =
      (σ0 \ μ1).image (fun x => insert (insert x μ1) F) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨σ, hσ, hTσ⟩, hFT⟩
      have hσ0T : σ0 ∈ T := hFT (by simp [F])
      obtain ⟨τ0, τ1, τ2, hTeq, h0c, h1c, h2c, _, h12, h23⟩ :=
        (mem_flagsOf_iff (hcard σ hσ)).mp hTσ
      have hσeq : σ = σ0 := by
        rw [hTeq] at hσ0T; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ0T
        have hσ0c := hcard σ0 hσ0
        rcases hσ0T with rfl | rfl | rfl | rfl <;> first | rfl | omega
      subst hσeq
      have hτ0eq : τ0 = μ0 := by
        have h : μ0 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      have hτ1eq : τ1 = μ1 := by
        have h : μ1 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      have hdiff : (τ2 \ μ1).card = 1 := by
        rw [Finset.card_sdiff_of_subset (hτ1eq ▸ h12), h2c, hμ1c]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
      have hxm : x ∈ τ2 \ μ1 := by rw [hx]; simp
      rw [Finset.mem_sdiff] at hxm
      have hτ2eq : τ2 = insert x μ1 := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rw [Finset.mem_insert]
          by_cases hym : y ∈ μ1
          · exact Or.inr hym
          · left; have : y ∈ τ2 \ μ1 := Finset.mem_sdiff.mpr ⟨hy, hym⟩
            rw [hx, Finset.mem_singleton] at this; exact this
        · rw [Finset.card_insert_of_notMem hxm.2, hμ1c, h2c]
      refine ⟨x, ⟨h23 hxm.1, hxm.2⟩, ?_⟩
      rw [hTeq, hτ0eq, hτ1eq, hτ2eq]
      ext y; simp only [F, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rintro ⟨x, ⟨hxσ, hx1⟩, rfl⟩
      refine ⟨⟨σ0, hσ0, (mem_flagsOf_iff (hcard σ0 hσ0)).mpr
        ⟨μ0, μ1, insert x μ1, by ext y; simp only [F, Finset.mem_insert, Finset.mem_singleton]; tauto,
          hμ0c, hμ1c, by rw [Finset.card_insert_of_notMem hx1, hμ1c],
          hμ01, Finset.subset_insert _ _,
          Finset.insert_subset_iff.mpr ⟨hxσ, hμ13⟩⟩⟩, Finset.subset_insert _ _⟩
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff_of_subset hμ13, hcard σ0 hσ0, hμ1c]; exact ⟨1, rfl⟩
  · intro x hx y hy hxy
    dsimp only at hxy
    rw [Finset.mem_coe, Finset.mem_sdiff] at hx hy
    have hmem : insert x μ1 ∈ insert (insert y μ1) F := by rw [← hxy]; simp
    rw [Finset.mem_insert] at hmem
    rcases hmem with h | h
    · have hxins : x ∈ insert y μ1 := by rw [← h]; simp
      rw [Finset.mem_insert] at hxins
      exact hxins.resolve_right hx.2
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at h
      have hσ0c := hcard σ0 hσ0
      have h3c : (insert x μ1).card = 3 := by rw [Finset.card_insert_of_notMem hx.2, hμ1c]
      rcases h with h | h | h <;> rw [h] at h3c <;> omega

lemma flagsOf_even_tri_case4 {V : Type*} [DecidableEq V] (tets : Finset (Finset V))
    (hcard : ∀ σ ∈ tets, σ.card = 4)
    (heven : ∀ F : Finset V, F.card = 3 → Even (tets.filter (F ⊆ ·)).card)
    {μ0 μ1 μ2 : Finset V}
    (hμ0c : μ0.card = 1) (hμ1c : μ1.card = 2) (hμ2c : μ2.card = 3)
    (hμ01 : μ0 ⊆ μ1) (hμ12 : μ1 ⊆ μ2) :
    let F : Finset (Finset V) := {μ0, μ1, μ2}
    Even ((tets.biUnion flagsOf).filter (F ⊆ ·)).card := by
  intro F
  have hbij : (tets.biUnion flagsOf).filter (F ⊆ ·) =
      (tets.filter (μ2 ⊆ ·)).image (fun σ => insert σ F) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨σ, hσ, hTσ⟩, hFT⟩
      obtain ⟨τ0, τ1, τ2, hTeq, h0c, h1c, h2c, _, _, h23⟩ :=
        (mem_flagsOf_iff (hcard σ hσ)).mp hTσ
      have hτ0eq : τ0 = μ0 := by
        have h : μ0 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      have hτ1eq : τ1 = μ1 := by
        have h : μ1 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      have hτ2eq : τ2 = μ2 := by
        have h : μ2 ∈ T := hFT (by simp [F])
        rw [hTeq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have hσc := hcard σ hσ
        rcases h with rfl | rfl | rfl | rfl <;> first | rfl | omega
      refine ⟨σ, ⟨hσ, hτ2eq ▸ h23⟩, ?_⟩
      rw [hTeq, hτ0eq, hτ1eq, hτ2eq]
      ext y; simp only [F, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rintro ⟨σ, ⟨hσ, hμ2σ⟩, rfl⟩
      refine ⟨⟨σ, hσ, (mem_flagsOf_iff (hcard σ hσ)).mpr
        ⟨μ0, μ1, μ2, by ext y; simp only [F, Finset.mem_insert, Finset.mem_singleton]; tauto,
          hμ0c, hμ1c, hμ2c, hμ01, hμ12, hμ2σ⟩⟩, Finset.subset_insert _ _⟩
  rw [hbij, Finset.card_image_of_injOn]
  · exact heven μ2 hμ2c
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    dsimp only at hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hσ₁ hσ₂
    have hmem : σ₁ ∈ insert σ₂ F := by rw [← hEq]; simp
    rw [Finset.mem_insert] at hmem
    rcases hmem with rfl | h
    · rfl
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at h
      have hc := hcard σ₁ hσ₁.1
      rcases h with rfl | rfl | rfl <;> omega

lemma even_tri_biUnion_flagsOf {V : Type*} [DecidableEq V] (tets : Finset (Finset V))
    (hcard : ∀ σ ∈ tets, σ.card = 4)
    (heven : ∀ F : Finset V, F.card = 3 → Even (tets.filter (F ⊆ ·)).card)
    (F : Finset (Finset V)) (hFcard : F.card = 3) :
    Even ((tets.biUnion flagsOf).filter (F ⊆ ·)).card := by
  by_cases hempty : ((tets.biUnion flagsOf).filter (F ⊆ ·)).card = 0
  · rw [hempty]; exact ⟨0, rfl⟩
  · obtain ⟨T0, hT0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    rw [Finset.mem_filter, Finset.mem_biUnion] at hT0
    obtain ⟨⟨σ0, hσ0, hT0σ⟩, hFT0⟩ := hT0
    obtain ⟨μ0, μ1, μ2, hT0eq, hμ0c, hμ1c, hμ2c, hμ01, hμ12, hμ23⟩ :=
      (mem_flagsOf_iff (hcard σ0 hσ0)).mp hT0σ
    have hdiff1 : (T0 \ F).card = 1 := by
      rw [Finset.card_sdiff_of_subset hFT0, (Finset.mem_filter.mp hT0σ).2.1, hFcard]
    obtain ⟨miss, hmiss⟩ := Finset.card_eq_one.mp hdiff1
    have hmissT0 : miss ∈ T0 := (Finset.mem_sdiff.mp (by rw [hmiss]; simp : miss ∈ T0 \ F)).1
    have hFeq : F = T0.erase miss := by
      ext x
      have hm : miss ∈ T0 \ F := by rw [hmiss]; simp
      simp only [Finset.mem_erase]
      constructor
      · intro hx; exact ⟨fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ hx), hFT0 hx⟩
      · rintro ⟨hne, hxT0⟩
        by_contra hxF
        have : x ∈ T0 \ F := Finset.mem_sdiff.mpr ⟨hxT0, hxF⟩
        rw [hmiss, Finset.mem_singleton] at this; exact hne this
    rw [hT0eq] at hmissT0 hFeq
    have hne01 : μ0 ≠ μ1 := fun h => by rw [h] at hμ0c; omega
    have hne02 : μ0 ≠ μ2 := fun h => by rw [h] at hμ0c; omega
    have hne03 : μ0 ≠ σ0 := fun h => by rw [h] at hμ0c; have := hcard σ0 hσ0; omega
    have hne12 : μ1 ≠ μ2 := fun h => by rw [h] at hμ1c; omega
    have hne13 : μ1 ≠ σ0 := fun h => by rw [h] at hμ1c; have := hcard σ0 hσ0; omega
    have hne23 : μ2 ≠ σ0 := fun h => by rw [h] at hμ2c; have := hcard σ0 hσ0; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmissT0
    rcases hmissT0 with rfl | rfl | rfl | rfl
    · have hF3 : F = {μ1, μ2, σ0} := by
        rw [hFeq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne01.symm, hne02.symm, hne03.symm]
      rw [hF3]; exact flagsOf_even_tri_case1 tets hcard hσ0 hμ1c hμ2c hμ12 hμ23
    · have hF3 : F = {μ0, μ2, σ0} := by
        rw [hFeq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne01, hne12.symm, hne13.symm]
      rw [hF3]; exact flagsOf_even_tri_case2 tets hcard hσ0 hμ0c hμ2c (hμ01.trans hμ12) hμ23
    · have hF3 : F = {μ0, μ1, σ0} := by
        rw [hFeq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne02, hne12, hne23.symm]
      rw [hF3]; exact flagsOf_even_tri_case3 tets hcard hσ0 hμ0c hμ1c hμ01 (hμ12.trans hμ23)
    · have hF3 : F = {μ0, μ1, μ2} := by
        rw [hFeq]; ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl | rfl⟩ <;> simp_all
        · rintro (rfl | rfl | rfl) <;> simp [hne03, hne13, hne23]
      rw [hF3]; exact flagsOf_even_tri_case4 tets hcard heven hμ0c hμ1c hμ2c hμ01 hμ12

/-- Barycentric subdivision `sd K` of a `GComplex V`. -/
def GComplex.sd {V : Type} [DecidableEq V] (K : GComplex V) : GComplex (Finset V) where
  act := actSet K.act
  act_one := actSet_one K.act K.act_one
  act_mul := actSet_mul K.act K.act_mul
  tets := K.tets.biUnion flagsOf
  R := K.R.biUnion flagsOf
  tet_card := by
    intro T hT
    obtain ⟨σ, _, hTσ⟩ := Finset.mem_biUnion.mp hT
    exact (Finset.mem_filter.mp hTσ).2.1
  tet_act := by
    intro T hT g
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    rw [Finset.mem_biUnion]
    refine ⟨actSet K.act σ g, K.tet_act σ hσ g, ?_⟩
    rw [flagsOf_act K.act K.act_one K.act_mul (K.tet_card σ hσ) g]
    exact Finset.mem_image_of_mem _ hTσ
  act_free := by
    intro T hT τ hτT g hg
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    have hτne : τ.Nonempty := (Finset.mem_filter.mp hTσ).2.2.1 τ hτT
    have hτsub : τ ⊆ σ :=
      Finset.mem_powerset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hTσ).1 hτT)
    exact K.actSet_sub_tet_eq_one hσ hτne hτsub (by rw [hg]; exact hτsub)
  tet_distinct_orbits := by
    intro T hT τ₁ hτ₁ τ₂ hτ₂ g hg
    obtain ⟨σ, _, hTσ⟩ := Finset.mem_biUnion.mp hT
    have hchain := (Finset.mem_filter.mp hTσ).2.2.2 τ₁ hτ₁ τ₂ hτ₂
    have hcard : τ₁.card = τ₂.card := by
      rw [← hg, actSet_card K.act K.act_one K.act_mul]
    rcases hchain with h | h
    · exact Finset.eq_of_subset_of_card_le h (le_of_eq hcard.symm)
    · exact (Finset.eq_of_subset_of_card_le h (le_of_eq hcard)).symm
  even_tri := even_tri_biUnion_flagsOf K.tets K.tet_card K.even_tri
  R_sub := Finset.biUnion_subset_biUnion_of_subset_left flagsOf K.R_sub
  R_cover := by
    intro T hT
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨ρ, hρR, g, hg⟩ := K.R_cover σ hσ
    rw [← hg, flagsOf_act K.act K.act_one K.act_mul (K.tet_card ρ (K.R_sub hρR)) g] at hTσ
    obtain ⟨T', hT'ρ, rfl⟩ := Finset.mem_image.mp hTσ
    exact ⟨T', Finset.mem_biUnion.mpr ⟨ρ, hρR, hT'ρ⟩, g, rfl⟩
  R_unique := by
    intro T₁ hT₁ T₂ hT₂ g hg
    obtain ⟨ρ₁, hρ₁R, hT₁ρ⟩ := Finset.mem_biUnion.mp hT₁
    obtain ⟨ρ₂, hρ₂R, hT₂ρ⟩ := Finset.mem_biUnion.mp hT₂
    have hT₂act : T₂ ∈ flagsOf (actSet K.act ρ₁ g) := by
      rw [← hg, flagsOf_act K.act K.act_one K.act_mul (K.tet_card ρ₁ (K.R_sub hρ₁R)) g]
      exact Finset.mem_image_of_mem _ hT₁ρ
    have hρeq : actSet K.act ρ₁ g = ρ₂ :=
      flagsOf_unique_top (by rw [actSet_card K.act K.act_one K.act_mul, K.tet_card ρ₁ (K.R_sub hρ₁R)])
        (K.tet_card ρ₂ (K.R_sub hρ₂R)) hT₂act hT₂ρ
    have hρ12 : ρ₁ = ρ₂ := K.R_unique ρ₁ hρ₁R ρ₂ hρ₂R g hρeq
    have hg1 : g = 1 := by
      rw [hρ12] at hρeq; exact K.tet_act_free (K.R_sub hρ₂R) hρeq
    rw [← hg, hg1, actSet_one (actSet K.act) (actSet_one K.act K.act_one)]
  pos := fun τ => if τ.Nonempty then (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, K.pos v else 0
  pos_act := by
    intro τ g
    by_cases hne : τ.Nonempty
    · have hneg : (actSet K.act τ g).Nonempty := (actSet_nonempty K.act g).mpr hne
      simp only [hne, hneg, ↓reduceIte, actSet_card K.act K.act_one K.act_mul,
        qmul_smul_left, qmul_sum_left]
      congr 1
      rw [actSet, Finset.sum_image (fun u _ v _ h => act_inj K.act K.act_one K.act_mul g h)]
      exact Finset.sum_congr rfl fun v _ => K.pos_act v g
    · have hneg : ¬ (actSet K.act τ g).Nonempty := by rwa [actSet_nonempty]
      simp only [hne, hneg, ↓reduceIte]
      ext i; fin_cases i <;> simp [qmul, mkQ]
  tet_in_base := by
    intro T hT
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨m, n, hmn⟩ := K.tet_in_base σ hσ
    refine ⟨m, n, fun τ hτT => ?_⟩
    have hτne : τ.Nonempty := (Finset.mem_filter.mp hTσ).2.2.1 τ hτT
    have hτsub : τ ⊆ σ :=
      Finset.mem_powerset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hTσ).1 hτT)
    simp only [hτne, ↓reduceIte]
    exact InTetConv_barycenter hτne fun v hv => hmn v (hτsub hv)

/-- **Theorem C**: Barycentric subdivision preserves `mod2Inv`. -/
theorem exists_mod2Inv_sd_eq {V : Type} [DecidableEq V] (K : GComplex V) {s : V → ZMod 2}
    {ord : V → ℕ} (hs : IsEquivSign K s) (hord : IsValidOrd K ord) :
    ∃ (s' : Finset V → ZMod 2) (ord' : Finset V → ℕ),
      IsEquivSign K.sd s' ∧ IsValidOrd K.sd ord' ∧
      mod2Inv K.sd s' ord' = mod2Inv K s ord := by
  obtain ⟨ord', hord'_valid, hord'_card⟩ := exists_validOrd_respecting K.sd Finset.card
    (fun τ _ g => actSet_card K.act K.act_one K.act_mul τ g)
  let s' : Finset V → ZMod 2 := fun τ =>
    open Classical in
    if h : ∃ v ∈ τ, ∀ w ∈ τ, ord v ≤ ord w then s h.choose else 0
  have hs'_val : ∀ τ : Finset V, ∀ v ∈ τ, (∀ w ∈ τ, ord v ≤ ord w) →
      Set.InjOn ord (τ : Set V) → s' τ = s v := by
    intro τ v hv hmin hinj
    classical
    have hex : ∃ x ∈ τ, ∀ w ∈ τ, ord x ≤ ord w := ⟨v, hv, hmin⟩
    simp only [s', hex, ↓reduceDIte]
    obtain ⟨hcm, hcmin⟩ := hex.choose_spec
    have heq : ord hex.choose = ord v := le_antisymm (hcmin v hv) (hmin hex.choose hcm)
    rw [hinj hcm hv heq]
  have hs'_equiv : IsEquivSign K.sd s' := by
    intro τ hτ g
    obtain ⟨T, hT, hτT⟩ := K.sd.mem_verts_iff.mp hτ
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    rw [flagsOf, Finset.mem_filter] at hTσ
    have hτne : τ.Nonempty := hTσ.2.2.1 τ hτT
    have hτsub : τ ⊆ σ :=
      Finset.mem_powerset.mp (Finset.mem_powerset.mp hTσ.1 hτT)
    have hτinj : Set.InjOn ord (τ : Set V) := (hord.injOn_tet hσ).mono hτsub
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image τ ord hτne
    have hτg_sub : actSet K.act τ g ⊆ actSet K.act σ g := actSet_subset K.act hτsub g
    have hτg_inj : Set.InjOn ord ((actSet K.act τ g : Finset V) : Set V) :=
      (hord.injOn_tet (K.tet_act σ hσ g)).mono hτg_sub
    have hv_verts : v ∈ K.verts := K.mem_verts_iff.mpr ⟨σ, hσ, hτsub hv⟩
    have hmin_g : ∀ w ∈ actSet K.act τ g, ord (K.act v g) ≤ ord w := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu_verts : u ∈ K.verts := K.mem_verts_iff.mpr ⟨σ, hσ, hτsub hu⟩
      rw [hord.1 v hv_verts g, hord.1 u hu_verts g]
      exact hmin u hu
    change s' (actSet K.act τ g) = s' τ + g.chi
    rw [hs'_val (actSet K.act τ g) (K.act v g) (Finset.mem_image_of_mem _ hv) hmin_g hτg_inj,
      hs'_val τ v hv hmin hτinj, hs v hv_verts g]
  refine ⟨s', ord', hs'_equiv, hord'_valid, ?_⟩
  unfold mod2Inv
  change ∑ T ∈ K.R.biUnion flagsOf, tetTerm s' ord' T = ∑ σ ∈ K.R, tetTerm s ord σ
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro σ hσR
    have hσ := K.R_sub hσR
    obtain ⟨v0, v1, v2, v3, hord4⟩ := exists_ordered4 ord (K.tet_card σ hσ) (hord.injOn_tet hσ)
    rcases hord4 with ⟨hσeq, h01, h12, h23⟩
    have hne01 : v0 ≠ v1 := fun h => by rw [h] at h01; omega
    have hne02 : v0 ≠ v2 := fun h => by rw [h] at h01; omega
    have hne03 : v0 ≠ v3 := fun h => by rw [h] at h01; omega
    have hne12 : v1 ≠ v2 := fun h => by rw [h] at h12; omega
    have hne13 : v1 ≠ v3 := fun h => by rw [h] at h12; omega
    have hne23 : v2 ≠ v3 := fun h => by rw [h] at h23; omega
    let Tstar : Finset (Finset V) := {{v3}, {v2, v3}, {v1, v2, v3}, σ}
    have hTstar_mem : Tstar ∈ flagsOf σ := by
      rw [mem_flagsOf_iff (K.tet_card σ hσ)]
      refine ⟨{v3}, {v2, v3}, {v1, v2, v3}, rfl, Finset.card_singleton _,
        Finset.card_pair hne23, by simp [hne12, hne13, hne23],
        by intro x; simp; tauto, by intro x; simp; tauto,
        by rw [hσeq]; intro x; simp; tauto⟩
    have hord4_flag : ∀ T ∈ flagsOf σ, ∀ τ0 τ1 τ2,
        T = {τ0, τ1, τ2, σ} → τ0.card = 1 → τ1.card = 2 → τ2.card = 3 →
        ordered4 ord' T τ0 τ1 τ2 σ := by
      intro T hT τ0 τ1 τ2 hTeq h0c h1c h2c
      have hTin : T ∈ K.sd.tets := Finset.mem_biUnion.mpr ⟨σ, hσ, hT⟩
      have hmem : ∀ τ ∈ T, τ ∈ K.sd.verts := fun τ hτ => K.sd.mem_verts_iff.mpr ⟨T, hTin, hτ⟩
      have hσc := K.tet_card σ hσ
      refine ⟨hTeq,
        hord'_card τ0 (hmem τ0 (by rw [hTeq]; simp)) τ1 (hmem τ1 (by rw [hTeq]; simp)) (by omega),
        hord'_card τ1 (hmem τ1 (by rw [hTeq]; simp)) τ2 (hmem τ2 (by rw [hTeq]; simp)) (by omega),
        hord'_card τ2 (hmem τ2 (by rw [hTeq]; simp)) σ (hmem σ (by rw [hTeq]; simp)) (by omega)⟩
    rw [Finset.sum_eq_single Tstar]
    · have hoT := hord4_flag Tstar hTstar_mem {v3} {v2, v3} {v1, v2, v3} rfl
        (Finset.card_singleton _) (Finset.card_pair hne23) (by simp [hne12, hne13, hne23])
      rw [tetTerm_eq s' ord' hoT, tetTerm_eq s ord ⟨hσeq, h01, h12, h23⟩]
      have hinj := hord.injOn_tet hσ
      have hs0 : s' {v3} = s v3 :=
        hs'_val {v3} v3 (by simp) (by intro w hw; simp at hw; subst hw; exact le_rfl)
          (hinj.mono (by rw [hσeq]; intro x; simp; tauto))
      have hs1 : s' {v2, v3} = s v2 :=
        hs'_val {v2, v3} v2 (by simp)
          (by intro w hw; simp at hw; rcases hw with rfl | rfl <;> omega)
          (hinj.mono (by rw [hσeq]; intro x; simp; tauto))
      have hs2 : s' {v1, v2, v3} = s v1 :=
        hs'_val {v1, v2, v3} v1 (by simp)
          (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> omega)
          (hinj.mono (by rw [hσeq]; intro x; simp; tauto))
      have hs3 : s' σ = s v0 :=
        hs'_val σ v0 (by rw [hσeq]; simp)
          (by intro w hw; rw [hσeq] at hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> omega)
          hinj
      rw [hs0, hs1, hs2, hs3]
      ring
    · intro T hT hTne
      obtain ⟨τ0, τ1, τ2, hTeq, h0c, h1c, h2c, h01', h12', h23'⟩ :=
        (mem_flagsOf_iff (K.tet_card σ hσ)).mp hT
      have hoT := hord4_flag T hT τ0 τ1 τ2 hTeq h0c h1c h2c
      rw [tetTerm_eq s' ord' hoT]
      have hinj := hord.injOn_tet hσ
      obtain ⟨m0, hm0, hmin0⟩ := Finset.exists_min_image τ0 ord (Finset.card_pos.mp (by omega))
      obtain ⟨m1, hm1, hmin1⟩ := Finset.exists_min_image τ1 ord (Finset.card_pos.mp (by omega))
      obtain ⟨m2, hm2, hmin2⟩ := Finset.exists_min_image τ2 ord (Finset.card_pos.mp (by omega))
      have hs0 : s' τ0 = s m0 := hs'_val τ0 m0 hm0 hmin0 (hinj.mono (h01'.trans (h12'.trans h23')))
      have hs1 : s' τ1 = s m1 := hs'_val τ1 m1 hm1 hmin1 (hinj.mono (h12'.trans h23'))
      have hs2 : s' τ2 = s m2 := hs'_val τ2 m2 hm2 hmin2 (hinj.mono h23')
      have hs3 : s' σ = s v0 :=
        hs'_val σ v0 (by rw [hσeq]; simp)
          (by intro w hw; rw [hσeq] at hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> omega)
          hinj
      rw [hs0, hs1, hs2, hs3]
      have hle23 : ord v0 ≤ ord m2 := by
        have : m2 ∈ σ := h23' hm2
        rw [hσeq] at this; simp at this; rcases this with rfl | rfl | rfl | rfl <;> omega
      have hle12 : ord m2 ≤ ord m1 := hmin2 m1 (h12' hm1)
      have hle01 : ord m1 ≤ ord m0 := hmin1 m0 (h01' hm0)
      by_cases eq01 : ord m0 = ord m1
      · have : m0 = m1 := hinj (h01'.trans (h12'.trans h23') hm0) (h12'.trans h23' hm1) eq01
        rw [this, zmod2_add_self, zero_mul, zero_mul]
      · by_cases eq12 : ord m1 = ord m2
        · have : m1 = m2 := hinj (h12'.trans h23' hm1) (h23' hm2) eq12
          rw [this, zmod2_add_self, mul_zero, zero_mul]
        · by_cases eq23 : ord m2 = ord v0
          · have : m2 = v0 := hinj (h23' hm2) (by rw [hσeq]; simp) eq23
            rw [this, zmod2_add_self, mul_zero]
          · exfalso
            have hm0σ : m0 ∈ σ := h01'.trans (h12'.trans h23') hm0
            have hm1σ : m1 ∈ σ := h12'.trans h23' hm1
            have hm2σ : m2 ∈ σ := h23' hm2
            rw [hσeq] at hm0σ hm1σ hm2σ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm0σ hm1σ hm2σ
            have hm_eq : m2 = v1 ∧ m1 = v2 ∧ m0 = v3 := by
              rcases hm2σ with rfl | rfl | rfl | rfl <;>
              rcases hm1σ with rfl | rfl | rfl | rfl <;>
              rcases hm0σ with rfl | rfl | rfl | rfl <;>
              first | exact ⟨rfl, rfl, rfl⟩ | omega
            obtain ⟨hm2_eq, hm1_eq, hm0_eq⟩ := hm_eq
            have hτ0_eq : τ0 = {v3} :=
              (Finset.eq_of_subset_of_card_le
                (Finset.singleton_subset_iff.mpr (hm0_eq ▸ hm0))
                (by rw [h0c, Finset.card_singleton])).symm
            have hτ1_eq : τ1 = {v2, v3} := by
              apply (Finset.eq_of_subset_of_card_le _ (by rw [h1c, Finset.card_pair hne23])).symm
              intro x hx; simp at hx
              rcases hx with rfl | rfl
              · exact hm1_eq ▸ hm1
              · exact h01' (hm0_eq ▸ hm0)
            have hτ2_eq : τ2 = {v1, v2, v3} := by
              apply (Finset.eq_of_subset_of_card_le _ (by simp [h2c, hne12, hne13, hne23])).symm
              intro x hx; simp at hx
              rcases hx with rfl | rfl | rfl
              · exact hm2_eq ▸ hm2
              · exact h12' (hm1_eq ▸ hm1)
              · exact h12' (h01' (hm0_eq ▸ hm0))
            apply hTne
            rw [hTeq, hτ0_eq, hτ1_eq, hτ2_eq]
    · intro hnot; exact absurd hTstar_mem hnot
  · intro σ₁ hσ₁ σ₂ hσ₂ hne
    change Disjoint (flagsOf σ₁) (flagsOf σ₂)
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    exact hne (flagsOf_unique_top (K.tet_card σ₁ (K.R_sub hσ₁))
      (K.tet_card σ₂ (K.R_sub hσ₂)) hT1 hT2)

/- ### Section 4: The join `J = C₈ * C₈'`, base complex `K₁ = sd J`, and Theorem D (`I(K₁) = 1`) -/

/-- The tetrahedron `T_{m, n} = {u_m, u_{m+1}, v_n, v_{n+1}}` of `J = C₈ * C₈'`. -/
def tetJ (m n : ZMod 8) : Finset Q16 :=
  {⟨false, m⟩, ⟨false, m + 1⟩, ⟨true, n⟩, ⟨true, n + 1⟩}

/-- All 64 tetrahedra of `J = C₈ * C₈'`, wrapped behind `Exists.choose` so Lean's elaborator
does not eagerly expand the 64-element image inside `Finset.biUnion`. -/
def tetsJ : Finset (Finset Q16) :=
  (show ∃ S : Finset (Finset Q16),
    S = (Finset.univ : Finset (ZMod 8 × ZMod 8)).image fun p => tetJ p.1 p.2 from ⟨_, rfl⟩).choose

lemma tetsJ_eq : tetsJ = (Finset.univ : Finset (ZMod 8 × ZMod 8)).image fun p => tetJ p.1 p.2 :=
  (show ∃ S : Finset (Finset Q16),
    S = (Finset.univ : Finset (ZMod 8 × ZMod 8)).image fun p => tetJ p.1 p.2 from ⟨_, rfl⟩).choose_spec

/-- The 4 orbit representatives `T_{0, 0}, T_{0, 1}, T_{0, 2}, T_{0, 3}` of `tetsJ`. -/
def repsJ : Finset (Finset Q16) :=
  (show ∃ S : Finset (Finset Q16),
    S = (Finset.univ : Finset (Fin 4)).image fun k => tetJ 0 (k.val : ZMod 8) from ⟨_, rfl⟩).choose

lemma repsJ_eq : repsJ = (Finset.univ : Finset (Fin 4)).image fun k => tetJ 0 (k.val : ZMod 8) :=
  (show ∃ S : Finset (Finset Q16),
    S = (Finset.univ : Finset (Fin 4)).image fun k => tetJ 0 (k.val : ZMod 8) from ⟨_, rfl⟩).choose_spec

lemma mem_tetsJ_iff {σ : Finset Q16} : σ ∈ tetsJ ↔ ∃ m n : ZMod 8, σ = tetJ m n := by
  rw [tetsJ_eq, Finset.mem_image]
  constructor
  · rintro ⟨⟨m, n⟩, _, rfl⟩; exact ⟨m, n, rfl⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), Finset.mem_univ _, rfl⟩

lemma mem_repsJ_iff {σ : Finset Q16} : σ ∈ repsJ ↔ ∃ k : Fin 4, σ = tetJ 0 (k.val : ZMod 8) := by
  rw [repsJ_eq, Finset.mem_image]
  constructor
  · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, Finset.mem_univ _, rfl⟩

lemma tetJ_card (m n : ZMod 8) : (tetJ m n).card = 4 := by
  revert m n; decide

lemma zmod8_consec_eq {a b : ZMod 8} (h : ({a, a + 1} : Finset (ZMod 8)) = {b, b + 1}) :
    a = b := by
  revert a b; decide

lemma tetJ_injective {m₁ n₁ m₂ n₂ : ZMod 8} (h : tetJ m₁ n₁ = tetJ m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hm : ({m₁, m₁ + 1} : Finset (ZMod 8)) = {m₂, m₂ + 1} := by
    ext k
    have hmem : (⟨false, k⟩ : Q16) ∈ tetJ m₁ n₁ ↔ (⟨false, k⟩ : Q16) ∈ tetJ m₂ n₂ := by rw [h]
    simpa [tetJ] using hmem
  have hn : ({n₁, n₁ + 1} : Finset (ZMod 8)) = {n₂, n₂ + 1} := by
    ext k
    have hmem : (⟨true, k⟩ : Q16) ∈ tetJ m₁ n₁ ↔ (⟨true, k⟩ : Q16) ∈ tetJ m₂ n₂ := by rw [h]
    simpa [tetJ] using hmem
  exact ⟨zmod8_consec_eq hm, zmod8_consec_eq hn⟩

lemma tetJ_act_false (m n p : ZMod 8) :
    actSet (· * ·) (tetJ m n) ⟨false, p⟩ = tetJ (m + p) (n - p) := by
  ext x
  simp only [actSet, tetJ, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · left; rw [Q16.mul_def]; rfl
    · right; left; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
    · right; right; left; rw [Q16.mul_def]; rfl
    · right; right; right; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨false, m⟩, Or.inl rfl, by rw [Q16.mul_def]; rfl⟩
    · exact ⟨⟨false, m + 1⟩, Or.inr (Or.inl rfl), by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩
    · exact ⟨⟨true, n⟩, Or.inr (Or.inr (Or.inl rfl)), by rw [Q16.mul_def]; rfl⟩
    · exact ⟨⟨true, n + 1⟩, Or.inr (Or.inr (Or.inr rfl)), by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩

lemma tetJ_act_true (m n q : ZMod 8) :
    actSet (· * ·) (tetJ m n) ⟨true, q⟩ = tetJ (n - q + 4) (m + q) := by
  ext x
  simp only [actSet, tetJ, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · right; right; left; rw [Q16.mul_def]; rfl
    · right; right; right; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
    · left; rw [Q16.mul_def]; rfl
    · right; left; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨true, n⟩, Or.inr (Or.inr (Or.inl rfl)), by rw [Q16.mul_def]; rfl⟩
    · exact ⟨⟨true, n + 1⟩, Or.inr (Or.inr (Or.inr rfl)), by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩
    · exact ⟨⟨false, m⟩, Or.inl rfl, by rw [Q16.mul_def]; rfl⟩
    · exact ⟨⟨false, m + 1⟩, Or.inr (Or.inl rfl), by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩

lemma tetsJ_act {σ : Finset Q16} (hσ : σ ∈ tetsJ) (g : Q16) :
    actSet (· * ·) σ g ∈ tetsJ := by
  obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ
  obtain ⟨sg, kg⟩ := g
  cases sg
  · rw [tetJ_act_false]; exact mem_tetsJ_iff.mpr ⟨m + kg, n - kg, rfl⟩
  · rw [tetJ_act_true]; exact mem_tetsJ_iff.mpr ⟨n - kg + 4, m + kg, rfl⟩

lemma zmod8_step_zero (m x d : ZMod 8)
    (h0 : x = m ∨ x = m + 1) (h1 : x + d = m ∨ x + d = m + 1)
    (h2 : x + (d + d) = m ∨ x + (d + d) = m + 1) : d = 0 := by
  revert m x d h0 h1 h2; decide

lemma zmod8_step_sub_zero (m x d : ZMod 8)
    (h0 : x = m ∨ x = m + 1) (h1 : x - d = m ∨ x - d = m + 1)
    (h2 : x - (d + d) = m ∨ x - (d + d) = m + 1) : d = 0 := by
  revert m x d h0 h1 h2; decide

lemma zmod8_add_four_absurd (m x : ZMod 8)
    (h0 : x = m ∨ x = m + 1) (h2 : x + 4 = m ∨ x + 4 = m + 1) : False := by
  revert m x h0 h2; decide

lemma zmod8_sub_four_absurd (m x : ZMod 8)
    (h0 : x = m ∨ x = m + 1) (h2 : x - 4 = m ∨ x - 4 = m + 1) : False := by
  revert m x h0 h2; decide

lemma zmod8_pair_unique (n n' : ZMod 8)
    (h1 : n = n' ∨ n = n' + 1) (h2 : n + 1 = n' ∨ n + 1 = n' + 1) : n' = n := by
  revert n n' h1 h2; decide

lemma zmod8_next_in_pair (m m' : ZMod 8) (h : m + 1 = m' ∨ m + 1 = m' + 1) :
    m' = m ∨ m' = m + 1 := by
  revert m m' h; decide

lemma zmod8_in_pair (m m' : ZMod 8) (h : m = m' ∨ m = m' + 1) :
    m' = m ∨ m' = m - 1 := by
  revert m m' h; decide

lemma tetsJ_face_act_free {m n : ZMod 8} {τ : Finset Q16} (hne : τ.Nonempty) (hτ : τ ⊆ tetJ m n)
    {g : Q16} (hg : actSet (· * ·) τ g = τ) : g = 1 := by
  have hpow : ∀ k : ℕ, ∀ x ∈ τ, x * g ^ k ∈ τ := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, ← mul_assoc]
      have hxk : x * g ^ k ∈ τ := ih x hx
      rw [← hg]
      exact Finset.mem_image_of_mem _ hxk
  obtain ⟨x, hx⟩ := hne
  have h0 : x ∈ tetJ m n := hτ hx
  have h1 : x * g ∈ tetJ m n := by simpa using hτ (hpow 1 x hx)
  have h2 : x * g ^ 2 ∈ tetJ m n := hτ (hpow 2 x hx)
  obtain ⟨sx, kx⟩ := x
  obtain ⟨sg, kg⟩ := g
  cases sg
  · have hg2 : (⟨false, kg⟩ : Q16) ^ 2 = ⟨false, kg + kg⟩ := by rw [sq, Q16.mul_def]; rfl
    rw [hg2] at h2
    cases sx
    · have hm1 : (⟨false, kx⟩ : Q16) * ⟨false, kg⟩ = ⟨false, kx + kg⟩ := rfl
      have hm2 : (⟨false, kx⟩ : Q16) * ⟨false, kg + kg⟩ = ⟨false, kx + (kg + kg)⟩ := rfl
      rw [hm1] at h1; rw [hm2] at h2
      simp only [tetJ, Finset.mem_insert, Finset.mem_singleton, Q16.mk.injEq,
        Bool.false_eq_true, true_and, false_and, or_false] at h0 h1 h2
      have hkg0 := zmod8_step_zero m kx kg h0 h1 h2
      rw [hkg0]; rfl
    · have hm1 : (⟨true, kx⟩ : Q16) * ⟨false, kg⟩ = ⟨true, kx - kg⟩ := rfl
      have hm2 : (⟨true, kx⟩ : Q16) * ⟨false, kg + kg⟩ = ⟨true, kx - (kg + kg)⟩ := rfl
      rw [hm1] at h1; rw [hm2] at h2
      simp only [tetJ, Finset.mem_insert, Finset.mem_singleton, Q16.mk.injEq,
        Bool.true_eq_false, true_and, false_and, false_or] at h0 h1 h2
      have hkg0 := zmod8_step_sub_zero n kx kg h0 h1 h2
      rw [hkg0]; rfl
  · have hg2 : (⟨true, kg⟩ : Q16) ^ 2 = ⟨false, 4⟩ := by rw [sq, Q16.mul_def]; simp [Q16.mul]
    rw [hg2] at h2
    cases sx
    · have hm : (⟨false, kx⟩ : Q16) * ⟨false, 4⟩ = ⟨false, kx + 4⟩ := rfl
      rw [hm] at h2
      simp only [tetJ, Finset.mem_insert, Finset.mem_singleton, Q16.mk.injEq,
        Bool.false_eq_true, true_and, false_and, or_false] at h0 h2
      exact absurd h2 (fun h => zmod8_add_four_absurd m kx h0 h)
    · have hm : (⟨true, kx⟩ : Q16) * ⟨false, 4⟩ = ⟨true, kx - 4⟩ := rfl
      rw [hm] at h2
      simp only [tetJ, Finset.mem_insert, Finset.mem_singleton, Q16.mk.injEq,
        Bool.true_eq_false, true_and, false_and, false_or] at h0 h2
      exact absurd h2 (fun h => zmod8_sub_four_absurd n kx h0 h)

lemma tetsJ_even_tri (F : Finset Q16) (hF : F.card = 3) :
    Even (tetsJ.filter (F ⊆ ·)).card := by
  by_cases hempty : (tetsJ.filter (F ⊆ ·)).card = 0
  · rw [hempty]; exact ⟨0, rfl⟩
  · obtain ⟨σ0, hσ0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    rw [Finset.mem_filter] at hσ0
    obtain ⟨hσ0J, hFσ0⟩ := hσ0
    obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ0J
    have hdiff : (tetJ m n \ F).card = 1 := by
      rw [Finset.card_sdiff_of_subset hFσ0, tetJ_card, hF]
    obtain ⟨miss, hmiss⟩ := Finset.card_eq_one.mp hdiff
    have hmiss_mem : miss ∈ tetJ m n :=
      (Finset.mem_sdiff.mp (by rw [hmiss]; simp : miss ∈ tetJ m n \ F)).1
    have hFeq : F = (tetJ m n).erase miss := by
      ext x
      have hm : miss ∈ tetJ m n \ F := by rw [hmiss]; simp
      simp only [Finset.mem_erase]
      constructor
      · intro hx; exact ⟨fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ hx), hFσ0 hx⟩
      · rintro ⟨hne, hx⟩
        by_contra hxF
        have : x ∈ tetJ m n \ F := Finset.mem_sdiff.mpr ⟨hx, hxF⟩
        rw [hmiss, Finset.mem_singleton] at this
        exact hne this
    have hne_z8 : ∀ k : ZMod 8, k ≠ k + 1 := by intro k; revert k; decide
    have hne_z8_sub : ∀ k : ZMod 8, k ≠ k - 1 := by intro k; revert k; decide
    simp only [tetJ, Finset.mem_insert, Finset.mem_singleton] at hmiss_mem
    rcases hmiss_mem with rfl | rfl | rfl | rfl
    · have hset : tetsJ.filter (F ⊆ ·) = {tetJ m n, tetJ (m + 1) n} := by
        ext σ
        simp only [Finset.mem_filter, tetsJ_eq, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨m', n'⟩, rfl⟩, hsub⟩
          have h1 : (⟨false, m + 1⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ, (hne_z8 m).symm])
          have h2 : (⟨true, n⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have h3 : (⟨true, n + 1⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have hn' : n' = n := zmod8_pair_unique n n' (by simpa [tetJ] using h2) (by simpa [tetJ] using h3)
          have hm' : m' = m ∨ m' = m + 1 := zmod8_next_in_pair m m' (by simpa [tetJ] using h1)
          rcases hm' with rfl | rfl <;> subst hn' <;> [left; right] <;> rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨(m, n), rfl⟩, hFσ0⟩
          · refine ⟨⟨(m + 1, n), rfl⟩, ?_⟩
            intro x hx; rw [hFeq] at hx
            simp only [tetJ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨hne, rfl | rfl | rfl | rfl⟩
            · exact absurd rfl hne
            · left; rfl
            · right; right; left; rfl
            · right; right; right; rfl
      rw [hset, Finset.card_pair (fun h => hne_z8 m (tetJ_injective h).1)]
      exact ⟨1, rfl⟩
    · have hset : tetsJ.filter (F ⊆ ·) = {tetJ m n, tetJ (m - 1) n} := by
        ext σ
        simp only [Finset.mem_filter, tetsJ_eq, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨m', n'⟩, rfl⟩, hsub⟩
          have h1 : (⟨false, m⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ, hne_z8 m])
          have h2 : (⟨true, n⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have h3 : (⟨true, n + 1⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have hn' : n' = n := zmod8_pair_unique n n' (by simpa [tetJ] using h2) (by simpa [tetJ] using h3)
          have hm' : m' = m ∨ m' = m - 1 := zmod8_in_pair m m' (by simpa [tetJ] using h1)
          rcases hm' with rfl | rfl <;> subst hn' <;> [left; right] <;> rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨(m, n), rfl⟩, hFσ0⟩
          · refine ⟨⟨(m - 1, n), rfl⟩, ?_⟩
            intro x hx; rw [hFeq] at hx
            simp only [tetJ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨hne, rfl | rfl | rfl | rfl⟩
            · right; left; congr 1; ring
            · exact absurd rfl hne
            · right; right; left; rfl
            · right; right; right; rfl
      rw [hset, Finset.card_pair (fun h => hne_z8_sub m (tetJ_injective h).1)]
      exact ⟨1, rfl⟩
    · have hset : tetsJ.filter (F ⊆ ·) = {tetJ m n, tetJ m (n + 1)} := by
        ext σ
        simp only [Finset.mem_filter, tetsJ_eq, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨m', n'⟩, rfl⟩, hsub⟩
          have h1 : (⟨false, m⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have h2 : (⟨false, m + 1⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have h3 : (⟨true, n + 1⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ, (hne_z8 n).symm])
          have hm' : m' = m := zmod8_pair_unique m m' (by simpa [tetJ] using h1) (by simpa [tetJ] using h2)
          have hn' : n' = n ∨ n' = n + 1 := zmod8_next_in_pair n n' (by simpa [tetJ] using h3)
          rcases hn' with rfl | rfl <;> subst hm' <;> [left; right] <;> rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨(m, n), rfl⟩, hFσ0⟩
          · refine ⟨⟨(m, n + 1), rfl⟩, ?_⟩
            intro x hx; rw [hFeq] at hx
            simp only [tetJ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨hne, rfl | rfl | rfl | rfl⟩
            · left; rfl
            · right; left; rfl
            · exact absurd rfl hne
            · right; right; left; rfl
      rw [hset, Finset.card_pair (fun h => hne_z8 n (tetJ_injective h).2)]
      exact ⟨1, rfl⟩
    · have hset : tetsJ.filter (F ⊆ ·) = {tetJ m n, tetJ m (n - 1)} := by
        ext σ
        simp only [Finset.mem_filter, tetsJ_eq, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨m', n'⟩, rfl⟩, hsub⟩
          have h1 : (⟨false, m⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have h2 : (⟨false, m + 1⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ])
          have h3 : (⟨true, n⟩ : Q16) ∈ tetJ m' n' := hsub (by rw [hFeq]; simp [tetJ, hne_z8 n])
          have hm' : m' = m := zmod8_pair_unique m m' (by simpa [tetJ] using h1) (by simpa [tetJ] using h2)
          have hn' : n' = n ∨ n' = n - 1 := zmod8_in_pair n n' (by simpa [tetJ] using h3)
          rcases hn' with rfl | rfl <;> subst hm' <;> [left; right] <;> rfl
        · rintro (rfl | rfl)
          · exact ⟨⟨(m, n), rfl⟩, hFσ0⟩
          · refine ⟨⟨(m, n - 1), rfl⟩, ?_⟩
            intro x hx; rw [hFeq] at hx
            simp only [tetJ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with ⟨hne, rfl | rfl | rfl | rfl⟩
            · left; rfl
            · right; left; rfl
            · right; right; right; congr 1; ring
            · exact absurd rfl hne
      rw [hset, Finset.card_pair (fun h => hne_z8_sub n (tetJ_injective h).2)]
      exact ⟨1, rfl⟩

lemma repsJ_sub : repsJ ⊆ tetsJ := by
  intro σ hσ
  obtain ⟨k, rfl⟩ := mem_repsJ_iff.mp hσ
  exact mem_tetsJ_iff.mpr ⟨0, (k.val : ZMod 8), rfl⟩

lemma repsJ_cover {σ : Finset Q16} (hσ : σ ∈ tetsJ) :
    ∃ ρ ∈ repsJ, ∃ g : Q16, actSet (· * ·) ρ g = σ := by
  obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ
  have hex : ∃ (k : Fin 4) (g : Q16), actSet (· * ·) (tetJ 0 (k.val : ZMod 8)) g = tetJ m n := by
    let k : Fin 4 := ⟨(m + n).val % 4, Nat.mod_lt _ (by norm_num)⟩
    by_cases hlt : (m + n).val < 4
    · refine ⟨k, ⟨false, m⟩, ?_⟩
      rw [tetJ_act_false, zero_add]
      congr 1
      have hk : ((k.val : ZMod 8)) = m + n := by
        have hv : k.val = (m + n).val := Nat.mod_eq_of_lt hlt
        rw [hv, ZMod.natCast_zmod_val]
      rw [hk]; ring
    · refine ⟨k, ⟨true, n⟩, ?_⟩
      rw [tetJ_act_true, zero_add]
      congr 1
      have hge : 4 ≤ (m + n).val := not_lt.mp hlt
      have hlt8 : (m + n).val < 8 := ZMod.val_lt (m + n)
      have hv : k.val + 4 = (m + n).val := by dsimp only [k]; omega
      have hk : (k.val : ZMod 8) + 4 = m + n := by
        have : ((k.val + 4 : ℕ) : ZMod 8) = ((m + n).val : ZMod 8) := congrArg Nat.cast hv
        push_cast at this
        simpa [ZMod.natCast_zmod_val] using this
      linear_combination hk
  obtain ⟨k, g, hg⟩ := hex
  exact ⟨tetJ 0 (k.val : ZMod 8), mem_repsJ_iff.mpr ⟨k, rfl⟩, g, hg⟩

lemma repsJ_unique {ρ₁ ρ₂ : Finset Q16} (h1 : ρ₁ ∈ repsJ) (h2 : ρ₂ ∈ repsJ) (g : Q16)
    (hg : actSet (· * ·) ρ₁ g = ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨k₁, rfl⟩ := mem_repsJ_iff.mp h1
  obtain ⟨k₂, rfl⟩ := mem_repsJ_iff.mp h2
  have hk : k₁ = k₂ := by
    obtain ⟨sg, kg⟩ := g
    cases sg
    · rw [tetJ_act_false] at hg
      obtain ⟨hm, hn⟩ := tetJ_injective hg
      have hsum : (k₁.val : ZMod 8) = (k₂.val : ZMod 8) := by linear_combination hm + hn
      have hv := congrArg ZMod.val hsum
      rw [ZMod.val_natCast_of_lt (by omega : k₁.val < 8),
        ZMod.val_natCast_of_lt (by omega : k₂.val < 8)] at hv
      exact Fin.ext hv
    · rw [tetJ_act_true] at hg
      obtain ⟨hm, hn⟩ := tetJ_injective hg
      have hsum : (k₁.val : ZMod 8) + 4 = (k₂.val : ZMod 8) := by linear_combination hm + hn
      have hfin : ∀ a b : Fin 4, (a.val : ZMod 8) + 4 ≠ (b.val : ZMod 8) := by decide
      exact absurd hsum (hfin k₁ k₂)
  rw [hk]

/-- The base `GComplex (Finset Q16)` `K₁ = sd J`, the first barycentric subdivision of
`J = C₈ * C₈'`. -/
def baseK1 : GComplex (Finset Q16) where
  act := actSet (· * ·)
  act_one := actSet_one (· * ·) mul_one
  act_mul := actSet_mul (· * ·) mul_assoc
  tets := tetsJ.biUnion flagsOf
  R := repsJ.biUnion flagsOf
  tet_card := by
    intro T hT
    obtain ⟨σ, _, hTσ⟩ := Finset.mem_biUnion.mp hT
    exact (mem_flagsOf_raw.mp hTσ).2.1
  tet_act := by
    intro T hT g
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    rw [Finset.mem_biUnion]
    obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ
    refine ⟨actSet (· * ·) (tetJ m n) g,
      tetsJ_act (mem_tetsJ_iff.mpr ⟨m, n, rfl⟩) g, ?_⟩
    rw [flagsOf_act (· * ·) mul_one mul_assoc (tetJ_card m n) g]
    exact Finset.mem_image_of_mem _ hTσ
  act_free := by
    intro T hT τ hτT g hg
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ
    have hτne : τ.Nonempty := (mem_flagsOf_raw.mp hTσ).2.2.1 τ hτT
    have hτsub : τ ⊆ tetJ m n := (mem_flagsOf_raw.mp hTσ).1 τ hτT
    exact tetsJ_face_act_free hτne hτsub hg
  tet_distinct_orbits := by
    intro T hT τ₁ hτ₁ τ₂ hτ₂ g hg
    obtain ⟨σ, _, hTσ⟩ := Finset.mem_biUnion.mp hT
    have hchain := (mem_flagsOf_raw.mp hTσ).2.2.2 τ₁ hτ₁ τ₂ hτ₂
    have hcard : τ₁.card = τ₂.card := by
      rw [← hg, actSet_card (· * ·) mul_one mul_assoc]
    rcases hchain with h | h
    · exact Finset.eq_of_subset_of_card_le h (le_of_eq hcard.symm)
    · exact (Finset.eq_of_subset_of_card_le h (le_of_eq hcard)).symm
  even_tri := even_tri_biUnion_flagsOf tetsJ
    (fun σ hσ => by obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ; exact tetJ_card m n)
    tetsJ_even_tri
  R_sub := Finset.biUnion_subset_biUnion_of_subset_left flagsOf repsJ_sub
  R_cover := by
    intro T hT
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨ρ, hρR, g, hg⟩ := repsJ_cover hσ
    have hρcard : ρ.card = 4 := by
      obtain ⟨k, rfl⟩ := mem_repsJ_iff.mp hρR; exact tetJ_card _ _
    rw [← hg, flagsOf_act (· * ·) mul_one mul_assoc hρcard g] at hTσ
    obtain ⟨T', hT'ρ, rfl⟩ := Finset.mem_image.mp hTσ
    exact ⟨T', Finset.mem_biUnion.mpr ⟨ρ, hρR, hT'ρ⟩, g, rfl⟩
  R_unique := by
    intro T₁ hT₁ T₂ hT₂ g hg
    obtain ⟨ρ₁, hρ₁R, hT₁ρ⟩ := Finset.mem_biUnion.mp hT₁
    obtain ⟨ρ₂, hρ₂R, hT₂ρ⟩ := Finset.mem_biUnion.mp hT₂
    have hρ₁c : ρ₁.card = 4 := by obtain ⟨k, rfl⟩ := mem_repsJ_iff.mp hρ₁R; exact tetJ_card _ _
    have hρ₂c : ρ₂.card = 4 := by obtain ⟨k, rfl⟩ := mem_repsJ_iff.mp hρ₂R; exact tetJ_card _ _
    have hT₂act : T₂ ∈ flagsOf (actSet (· * ·) ρ₁ g) := by
      rw [← hg, flagsOf_act (· * ·) mul_one mul_assoc hρ₁c g]
      exact Finset.mem_image_of_mem _ hT₁ρ
    have hρeq : actSet (· * ·) ρ₁ g = ρ₂ :=
      flagsOf_unique_top (by rw [actSet_card (· * ·) mul_one mul_assoc, hρ₁c]) hρ₂c hT₂act hT₂ρ
    have hρ12 : ρ₁ = ρ₂ := repsJ_unique hρ₁R hρ₂R g hρeq
    have hg1 : g = 1 := by
      rw [hρ12] at hρeq
      obtain ⟨k, rfl⟩ := mem_repsJ_iff.mp hρ₂R
      exact tetsJ_face_act_free (Finset.card_pos.mp (by rw [tetJ_card]; norm_num)) Subset.rfl hρeq
    rw [← hg, hg1, actSet_one (actSet (· * ·)) (actSet_one (· * ·) mul_one)]
  pos := fun τ => if τ.Nonempty then (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, v.toQuat else 0
  pos_act := by
    intro τ g
    by_cases hne : τ.Nonempty
    · have hneg : (actSet (· * ·) τ g).Nonempty := (actSet_nonempty (· * ·) g).mpr hne
      simp only [hne, hneg, ↓reduceIte, actSet_card (· * ·) mul_one mul_assoc,
        qmul_smul_left, qmul_sum_left]
      congr 1
      rw [actSet, Finset.sum_image (fun u _ v _ h => act_inj (· * ·) mul_one mul_assoc g h)]
      exact Finset.sum_congr rfl fun v _ => Q16.toQuat_mul v g
    · have hneg : ¬ (actSet (· * ·) τ g).Nonempty := by rwa [actSet_nonempty]
      simp only [hne, hneg, ↓reduceIte]
      ext i; fin_cases i <;> simp [qmul, mkQ]
  tet_in_base := by
    intro T hT
    obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ
    refine ⟨m, n, fun τ hτT => ?_⟩
    have hτne : τ.Nonempty := (mem_flagsOf_raw.mp hTσ).2.2.1 τ hτT
    have hτsub : τ ⊆ tetJ m n := (mem_flagsOf_raw.mp hTσ).1 τ hτT
    simp only [hτne, ↓reduceIte]
    apply InTetConv_barycenter hτne
    intro v hv
    have hvmem := hτsub hv
    simp only [tetJ, Finset.mem_insert, Finset.mem_singleton] at hvmem
    rcases hvmem with rfl | rfl | rfl | rfl
    · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

/-- Closed-form helper for cross-edges and tetrahedra in `s0_J`. -/
def pairFormula (m n : ZMod 8) : ZMod 2 :=
  if (m + n).val % 2 = 0 then (m.val : ZMod 2)
  else ((m.val + (m + n).val / 4 : ℕ) : ZMod 2)

lemma pairFormula_act_false (m n p : ZMod 8) :
    pairFormula (m + p) (n - p) = pairFormula m n + (⟨false, p⟩ : Q16).chi := by
  revert m n p; decide

lemma pairFormula_act_true (m n q : ZMod 8) :
    pairFormula (n - q + 4) (m + q) = pairFormula m n + (⟨true, q⟩ : Q16).chi := by
  revert m n q; decide

/-- Explicit closed-form `χ`-equivariant sign on faces of `J` (vertices of `baseK1`). -/
def s0J (τ : Finset Q16) : ZMod 2 :=
  if τ.card = 1 ∨ τ.card = 3 then
    ∑ x ∈ τ, x.chi
  else if τ.card = 2 then
    let us := τ.filter (fun x => !x.side)
    let vs := τ.filter (fun x => x.side)
    if us.card = 1 ∧ vs.card = 1 then
      pairFormula (∑ x ∈ us, x.idx) (∑ x ∈ vs, x.idx)
    else
      ∑ x ∈ τ.filter (fun x => (⟨x.side, x.idx + 1⟩ : Q16) ∈ τ), x.chi
  else
    let uStart := τ.filter (fun x => !x.side ∧ (⟨false, x.idx + 1⟩ : Q16) ∈ τ)
    let vStart := τ.filter (fun x => x.side ∧ (⟨true, x.idx + 1⟩ : Q16) ∈ τ)
    pairFormula (∑ x ∈ uStart, x.idx) (∑ x ∈ vStart, x.idx)

lemma s0J_singleton (a : Q16) : s0J {a} = a.chi := by
  simp [s0J]

lemma s0J_same_side (s : Bool) (k : ZMod 8) :
    s0J ({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16) = (⟨s, k⟩ : Q16).chi := by
  have hne1 : k ≠ k + 1 := (show ∀ x : ZMod 8, x ≠ x + 1 by decide) k
  have hne2 : k + 1 + 1 ≠ k := (show ∀ x : ZMod 8, x + 1 + 1 ≠ x by decide) k
  have hne3 : k + 1 + 1 ≠ k + 1 := (show ∀ x : ZMod 8, x + 1 + 1 ≠ x + 1 by decide) k
  have hne : (⟨s, k⟩ : Q16) ≠ ⟨s, k + 1⟩ := by simp [hne1]
  have hcard : ({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16).card = 2 := Finset.card_pair hne
  have h2 : ¬ (2 = 1 ∨ 2 = 3) := by decide
  have hcond : ¬ (({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16).filter (fun x => !x.side)).card = 1 ∨
      ¬ (({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16).filter (fun x => x.side)).card = 1 := by
    cases s
    · right
      have h0 : ({⟨false, k⟩, ⟨false, k + 1⟩} : Finset Q16).filter (fun x => x.side) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> simp
      rw [h0]; simp
    · left
      have h0 : ({⟨true, k⟩, ⟨true, k + 1⟩} : Finset Q16).filter (fun x => !x.side) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> simp
      rw [h0]; simp
  have hcond' : ¬ ((({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16).filter (fun x => !x.side)).card = 1 ∧
      (({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16).filter (fun x => x.side)).card = 1) := by
    tauto
  have hfilt : (({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16).filter fun x =>
      (⟨x.side, x.idx + 1⟩ : Q16) ∈ ({⟨s, k⟩, ⟨s, k + 1⟩} : Finset Q16)) = {⟨s, k⟩} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · simp [hne2, hne3] at h
    · rintro rfl; simp
  simp only [s0J, hcard, h2, hcond', ↓reduceIte, hfilt, Finset.sum_singleton]

lemma s0J_cross_side (a b : ZMod 8) :
    s0J ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16) = pairFormula a b := by
  have hne : (⟨false, a⟩ : Q16) ≠ ⟨true, b⟩ := by simp
  have hcard : ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16).card = 2 := Finset.card_pair hne
  have h2 : ¬ (2 = 1 ∨ 2 = 3) := by decide
  have hu : ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16).filter (fun x => !x.side) = {⟨false, a⟩} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩ <;> simp_all
    · rintro rfl; simp
  have hv : ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16).filter (fun x => x.side) = {⟨true, b⟩} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩ <;> simp_all
    · rintro rfl; simp
  simp only [s0J, hcard, h2, hu, hv, Finset.card_singleton, and_self, ↓reduceIte,
    Finset.sum_singleton]

lemma s0J_triple {a b c : Q16} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    s0J ({a, b, c} : Finset Q16) = a.chi + b.chi + c.chi := by
  have hcard : ({a, b, c} : Finset Q16).card = 3 := by simp [hab, hac, hbc]
  simp [s0J, hcard, hab, hac, hbc, add_assoc]

lemma s0J_tetJ (m n : ZMod 8) : s0J (tetJ m n) = pairFormula m n := by
  have h4 : ¬ (4 = 1 ∨ 4 = 3) := by decide
  have h42 : ¬ (4 = 2) := by decide
  have hne1 : m + 1 + 1 ≠ m := (show ∀ x : ZMod 8, x + 1 + 1 ≠ x by decide) m
  have hne2 : m + 1 + 1 ≠ m + 1 := (show ∀ x : ZMod 8, x + 1 + 1 ≠ x + 1 by decide) m
  have hne3 : n + 1 + 1 ≠ n := (show ∀ x : ZMod 8, x + 1 + 1 ≠ x by decide) n
  have hne4 : n + 1 + 1 ≠ n + 1 := (show ∀ x : ZMod 8, x + 1 + 1 ≠ x + 1 by decide) n
  have hu : ((tetJ m n).filter fun x => !x.side ∧ (⟨false, x.idx + 1⟩ : Q16) ∈ tetJ m n) =
      {⟨false, m⟩} := by
    ext x; simp only [tetJ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hs, hnext⟩ <;> simp_all
    · rintro rfl; simp
  have hv : ((tetJ m n).filter fun x => x.side ∧ (⟨true, x.idx + 1⟩ : Q16) ∈ tetJ m n) =
      {⟨true, n⟩} := by
    ext x; simp only [tetJ, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hs, hnext⟩ <;> simp_all
    · rintro rfl; simp
  simp only [s0J, tetJ_card, h4, h42, ↓reduceIte, hu, hv, Finset.sum_singleton]

/-- Verification that `s0J` is `χ`-equivariant on every nonempty face of every `tetJ m n`. -/
lemma s0J_equiv_face {m n : ZMod 8} {τ : Finset Q16} (hne : τ.Nonempty) (hτ : τ ⊆ tetJ m n)
    (g : Q16) : s0J (actSet (· * ·) τ g) = s0J τ + g.chi := by
  have hcard : (actSet (· * ·) τ g).card = τ.card := actSet_card (· * ·) mul_one mul_assoc τ g
  have hle4 : τ.card ≤ 4 := by rw [← tetJ_card m n]; exact Finset.card_le_card hτ
  have hge1 : 1 ≤ τ.card := hne.card_pos
  have hsum_chi : ∀ k : ℕ, τ.card = k →
      ∑ x ∈ actSet (· * ·) τ g, x.chi = (∑ x ∈ τ, x.chi) + (k : ZMod 2) * g.chi := by
    intro k hk
    rw [actSet, Finset.sum_image (fun u _ v _ h => act_inj (· * ·) mul_one mul_assoc g h)]
    calc ∑ x ∈ τ, (x * g).chi
        = ∑ x ∈ τ, (x.chi + g.chi) := Finset.sum_congr rfl fun x _ => Q16.chi_mul x g
      _ = (∑ x ∈ τ, x.chi) + ∑ _x ∈ τ, g.chi := Finset.sum_add_distrib
      _ = (∑ x ∈ τ, x.chi) + (k : ZMod 2) * g.chi := by rw [Finset.sum_const, hk, nsmul_eq_mul]
  interval_cases hc : τ.card
  · -- card = 1
    simp only [s0J, hcard, hc, true_or, ↓reduceIte]
    rw [hsum_chi 1 rfl]; simp
  · -- card = 2
    have h6 : τ = {⟨false, m⟩, ⟨false, m + 1⟩} ∨ τ = {⟨true, n⟩, ⟨true, n + 1⟩} ∨
        τ = {⟨false, m⟩, ⟨true, n⟩} ∨ τ = {⟨false, m⟩, ⟨true, n + 1⟩} ∨
        τ = {⟨false, m + 1⟩, ⟨true, n⟩} ∨ τ = {⟨false, m + 1⟩, ⟨true, n + 1⟩} := by
      have hpair_ex : ∃ a b : Q16, a ∈ tetJ m n ∧ b ∈ tetJ m n ∧ a ≠ b ∧ τ = {a, b} := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
        exact ⟨a, b, hτ (by simp), hτ (by simp), hab, rfl⟩
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hpair_ex
      simp only [tetJ, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hab
      all_goals try (left; rfl)
      all_goals try (left; exact Finset.pair_comm _ _)
      all_goals try (right; left; rfl)
      all_goals try (right; left; exact Finset.pair_comm _ _)
      all_goals try (right; right; left; rfl)
      all_goals try (right; right; left; exact Finset.pair_comm _ _)
      all_goals try (right; right; right; left; rfl)
      all_goals try (right; right; right; left; exact Finset.pair_comm _ _)
      all_goals try (right; right; right; right; left; rfl)
      all_goals try (right; right; right; right; left; exact Finset.pair_comm _ _)
      all_goals try (right; right; right; right; right; rfl)
      all_goals try (right; right; right; right; right; exact Finset.pair_comm _ _)
    have hsame_false : ∀ (k : ZMod 8) (g : Q16),
        s0J (actSet (· * ·) ({⟨false, k⟩, ⟨false, k + 1⟩} : Finset Q16) g) =
        s0J ({⟨false, k⟩, ⟨false, k + 1⟩} : Finset Q16) + g.chi := by
      intro k ⟨sg, kg⟩
      cases sg
      · have hact : actSet (· * ·) ({⟨false, k⟩, ⟨false, k + 1⟩} : Finset Q16) ⟨false, kg⟩ =
            {⟨false, k + kg⟩, ⟨false, (k + kg) + 1⟩} := by
          ext x; simp only [actSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩
            · left; rw [Q16.mul_def]; rfl
            · right; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
          · rintro (rfl | rfl)
            · exact ⟨⟨false, k⟩, Or.inl rfl, rfl⟩
            · exact ⟨⟨false, k + 1⟩, Or.inr rfl, by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩
        rw [hact, s0J_same_side, s0J_same_side]
        exact Q16.chi_mul ⟨false, k⟩ ⟨false, kg⟩
      · have hact : actSet (· * ·) ({⟨false, k⟩, ⟨false, k + 1⟩} : Finset Q16) ⟨true, kg⟩ =
            {⟨true, k + kg⟩, ⟨true, (k + kg) + 1⟩} := by
          ext x; simp only [actSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩
            · left; rw [Q16.mul_def]; rfl
            · right; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
          · rintro (rfl | rfl)
            · exact ⟨⟨false, k⟩, Or.inl rfl, rfl⟩
            · exact ⟨⟨false, k + 1⟩, Or.inr rfl, by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩
        rw [hact, s0J_same_side, s0J_same_side]
        exact Q16.chi_mul ⟨false, k⟩ ⟨true, kg⟩
    have hsame_true : ∀ (k : ZMod 8) (g : Q16),
        s0J (actSet (· * ·) ({⟨true, k⟩, ⟨true, k + 1⟩} : Finset Q16) g) =
        s0J ({⟨true, k⟩, ⟨true, k + 1⟩} : Finset Q16) + g.chi := by
      intro k ⟨sg, kg⟩
      cases sg
      · have hact : actSet (· * ·) ({⟨true, k⟩, ⟨true, k + 1⟩} : Finset Q16) ⟨false, kg⟩ =
            {⟨true, k - kg⟩, ⟨true, (k - kg) + 1⟩} := by
          ext x; simp only [actSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩
            · left; rw [Q16.mul_def]; rfl
            · right; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
          · rintro (rfl | rfl)
            · exact ⟨⟨true, k⟩, Or.inl rfl, rfl⟩
            · exact ⟨⟨true, k + 1⟩, Or.inr rfl, by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩
        rw [hact, s0J_same_side, s0J_same_side]
        exact Q16.chi_mul ⟨true, k⟩ ⟨false, kg⟩
      · have hact : actSet (· * ·) ({⟨true, k⟩, ⟨true, k + 1⟩} : Finset Q16) ⟨true, kg⟩ =
            {⟨false, k - kg + 4⟩, ⟨false, (k - kg + 4) + 1⟩} := by
          ext x; simp only [actSet, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩
            · left; rw [Q16.mul_def]; rfl
            · right; rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring
          · rintro (rfl | rfl)
            · exact ⟨⟨true, k⟩, Or.inl rfl, rfl⟩
            · exact ⟨⟨true, k + 1⟩, Or.inr rfl, by rw [Q16.mul_def]; simp only [Q16.mul]; congr 1; ring⟩
        rw [hact, s0J_same_side, s0J_same_side]
        exact Q16.chi_mul ⟨true, k⟩ ⟨true, kg⟩
    have hcross : ∀ (a b : ZMod 8) (g : Q16),
        s0J (actSet (· * ·) ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16) g) =
        s0J ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16) + g.chi := by
      intro a b ⟨sg, kg⟩
      cases sg
      · have hact : actSet (· * ·) ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16) ⟨false, kg⟩ =
            {⟨false, a + kg⟩, ⟨true, b - kg⟩} := by
          ext x; simp [actSet, Q16.mul_def, Q16.mul]
        rw [hact, s0J_cross_side, s0J_cross_side]
        exact pairFormula_act_false a b kg
      · have hact : actSet (· * ·) ({⟨false, a⟩, ⟨true, b⟩} : Finset Q16) ⟨true, kg⟩ =
            {⟨false, b - kg + 4⟩, ⟨true, a + kg⟩} := by
          ext x; simp [actSet, Q16.mul_def, Q16.mul]; tauto
        rw [hact, s0J_cross_side, s0J_cross_side]
        exact pairFormula_act_true a b kg
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsame_false m g
    · exact hsame_true n g
    · exact hcross m n g
    · exact hcross m (n + 1) g
    · exact hcross (m + 1) n g
    · exact hcross (m + 1) (n + 1) g
  · -- card = 3
    simp only [s0J, hcard, hc, or_true, ↓reduceIte]
    rw [hsum_chi 3 rfl]
    have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
    rw [h3, one_mul]
  · -- card = 4 (`τ = tetJ m n`)
    have hτeq : τ = tetJ m n := Finset.eq_of_subset_of_card_le hτ (by rw [tetJ_card, hc])
    subst hτeq
    obtain ⟨sg, kg⟩ := g
    cases sg
    · rw [tetJ_act_false, s0J_tetJ, s0J_tetJ]; exact pairFormula_act_false m n kg
    · rw [tetJ_act_true, s0J_tetJ, s0J_tetJ]; exact pairFormula_act_true m n kg

lemma s0J_isEquivSign : IsEquivSign baseK1 s0J := by
  intro τ hτ g
  obtain ⟨T, hT, hτT⟩ := baseK1.mem_verts_iff.mp hτ
  obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
  obtain ⟨m, n, rfl⟩ := mem_tetsJ_iff.mp hσ
  have hraw := mem_flagsOf_raw.mp hTσ
  exact s0J_equiv_face (hraw.2.2.1 τ hτT) (hraw.1 τ hτT) g

/-- The 24 ordered triples of distinct elements of `Fin 4`, indexing the 24 flags inside any
4-element simplex. -/
def triples24 : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- Bijection between `triples24` and `flagsOf σ` for any 4-element simplex `σ = image v univ`. -/
lemma flagsOf_eq_image_triples24 {V : Type*} [DecidableEq V] (v : Fin 4 → V)
    (hv : Function.Injective v) :
    let σ : Finset V := Finset.univ.image v
    flagsOf σ = triples24.image fun t =>
      {{v t.1}, {v t.1, v t.2.1}, {v t.1, v t.2.1, v t.2.2}, σ} := by
  intro σ
  have hσcard : σ.card = 4 := by rw [Finset.card_image_of_injective _ hv]; simp
  ext T
  rw [mem_flagsOf_iff hσcard, Finset.mem_image]
  constructor
  · rintro ⟨τ0, τ1, τ2, rfl, h0c, h1c, h2c, h01, h12, h23⟩
    obtain ⟨x0, rfl⟩ := Finset.card_eq_one.mp h0c
    have hx0σ : x0 ∈ σ := h23 (h12 (h01 (by simp)))
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hx0σ
    have hd1 : (τ1 \ {v i0}).card = 1 := by
      rw [Finset.card_sdiff_of_subset h01, h1c, Finset.card_singleton]
    obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp hd1
    have hx1m : x1 ∈ τ1 \ {v i0} := by rw [hx1]; simp
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx1m
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (h23 (h12 hx1m.1))
    have hτ1 : τ1 = {v i0, v i1} := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases h : y = v i0
        · exact Or.inl h
        · right; have : y ∈ τ1 \ {v i0} := Finset.mem_sdiff.mpr ⟨hy, by simp [h]⟩
          rw [hx1, Finset.mem_singleton] at this; exact this
      · rw [Finset.card_pair (Ne.symm hx1m.2), h1c]
    have hd2 : (τ2 \ τ1).card = 1 := by rw [Finset.card_sdiff_of_subset h12, h2c, h1c]
    obtain ⟨x2, hx2⟩ := Finset.card_eq_one.mp hd2
    have hx2m : x2 ∈ τ2 \ τ1 := by rw [hx2]; simp
    rw [Finset.mem_sdiff] at hx2m
    obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp (h23 hx2m.1)
    have hτ2 : τ2 = {v i0, v i1, v i2} := by
      have hne02 : v i2 ≠ v i0 := fun h => hx2m.2 (by rw [hτ1, h]; simp)
      have hne12 : v i2 ≠ v i1 := fun h => hx2m.2 (by rw [hτ1, h]; simp)
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        by_cases h : y ∈ τ1
        · rw [hτ1] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
        · have : y ∈ τ2 \ τ1 := Finset.mem_sdiff.mpr ⟨hy, h⟩
          rw [hx2, Finset.mem_singleton] at this; simp [this]
      · have hne01 : v i0 ≠ v i1 := Ne.symm hx1m.2
        simp [h2c, hne01, hne02.symm, hne12.symm]
    refine ⟨(i0, i1, i2), ?_, ?_⟩
    · simp only [triples24, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => hx1m.2 (congrArg v h.symm),
        fun h => hx2m.2 (by rw [hτ1, ← h]; simp),
        fun h => hx2m.2 (by rw [hτ1, ← h]; simp)⟩
    · rw [hτ1, hτ2]
  · rintro ⟨⟨i0, i1, i2⟩, ht, rfl⟩
    simp only [triples24, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨h01, h02, h12⟩ := ht
    have hv01 : v i0 ≠ v i1 := fun h => h01 (hv h)
    have hv02 : v i0 ≠ v i2 := fun h => h02 (hv h)
    have hv12 : v i1 ≠ v i2 := fun h => h12 (hv h)
    refine ⟨{v i0}, {v i0, v i1}, {v i0, v i1, v i2}, rfl,
      Finset.card_singleton _, Finset.card_pair hv01, by simp [hv01, hv02, hv12],
      by intro x; simp; tauto, by intro x; simp; tauto, ?_⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma triples24_map_injOn {V : Type*} [DecidableEq V] (v : Fin 4 → V)
    (hv : Function.Injective v) :
    let σ : Finset V := Finset.univ.image v
    Set.InjOn (fun t : Fin 4 × Fin 4 × Fin 4 =>
      ({{v t.1}, {v t.1, v t.2.1}, {v t.1, v t.2.1, v t.2.2}, σ} : Finset (Finset V)))
      (triples24 : Set (Fin 4 × Fin 4 × Fin 4)) := by
  intro σ
  have hσcard : σ.card = 4 := by rw [Finset.card_image_of_injective _ hv]; simp
  intro ⟨a0, a1, a2⟩ ha ⟨b0, b1, b2⟩ hb hEq
  simp only [Finset.mem_coe, triples24, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  dsimp only at hEq
  have ha01 : v a0 ≠ v a1 := fun h => ha.1 (hv h)
  have ha02 : v a0 ≠ v a2 := fun h => ha.2.1 (hv h)
  have ha12 : v a1 ≠ v a2 := fun h => ha.2.2 (hv h)
  have hb01 : v b0 ≠ v b1 := fun h => hb.1 (hv h)
  have hb02 : v b0 ≠ v b2 := fun h => hb.2.1 (hv h)
  have hb12 : v b1 ≠ v b2 := fun h => hb.2.2 (hv h)
  have hc1a : ({v a0} : Finset V).card = 1 := Finset.card_singleton _
  have hc2a : ({v a0, v a1} : Finset V).card = 2 := Finset.card_pair ha01
  have hc3a : ({v a0, v a1, v a2} : Finset V).card = 3 := by simp [ha01, ha02, ha12]
  have hc1b : ({v b0} : Finset V).card = 1 := Finset.card_singleton _
  have hc2b : ({v b0, v b1} : Finset V).card = 2 := Finset.card_pair hb01
  have hc3b : ({v b0, v b1, v b2} : Finset V).card = 3 := by simp [hb01, hb02, hb12]
  have heq0 : ({v a0} : Finset V) = {v b0} := by
    have hmem : ({v a0} : Finset V) ∈ ({{v b0}, {v b0, v b1}, {v b0, v b1, v b2}, σ} : Finset (Finset V)) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · rw [h] at hc1a; omega
    · rw [h] at hc1a; omega
    · rw [h] at hc1a; omega
  have heq1 : ({v a0, v a1} : Finset V) = {v b0, v b1} := by
    have hmem : ({v a0, v a1} : Finset V) ∈ ({{v b0}, {v b0, v b1}, {v b0, v b1, v b2}, σ} : Finset (Finset V)) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · rw [h] at hc2a; omega
    · exact h
    · rw [h] at hc2a; omega
    · rw [h] at hc2a; omega
  have heq2 : ({v a0, v a1, v a2} : Finset V) = {v b0, v b1, v b2} := by
    have hmem : ({v a0, v a1, v a2} : Finset V) ∈ ({{v b0}, {v b0, v b1}, {v b0, v b1, v b2}, σ} : Finset (Finset V)) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · rw [h] at hc3a; omega
    · rw [h] at hc3a; omega
    · exact h
    · rw [h] at hc3a; omega
  have h0 : a0 = b0 := hv (Finset.singleton_injective heq0)
  subst h0
  have h1 : a1 = b1 := by
    have hmem : v a1 ∈ ({v a0, v b1} : Finset V) := by rw [← heq1]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hv (hmem.resolve_left ha01.symm)
  subst h1
  have h2 : a2 = b2 := by
    have hmem : v a2 ∈ ({v a0, v a1, v b2} : Finset V) := by rw [← heq2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd h.symm ha02
    · exact absurd h.symm ha12
    · exact hv h
  subst h2; rfl

/-- The 4 vertices of representative tetrahedron `T_{0, k}` (`k : Fin 4`). -/
def repVert (k : Fin 4) : Fin 4 → Q16
  | 0 => ⟨false, 0⟩
  | 1 => ⟨false, 1⟩
  | 2 => ⟨true, (k.val : ZMod 8)⟩
  | 3 => ⟨true, (k.val : ZMod 8) + 1⟩

lemma repVert_inj (k : Fin 4) : Function.Injective (repVert k) := by
  intro i j h; revert k i j h; decide

lemma repVert_image (k : Fin 4) : Finset.univ.image (repVert k) = tetJ 0 (k.val : ZMod 8) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, tetJ, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [repVert]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Pure Finset-free evaluation of `s0J` on the 4 flag levels of `T_{0, k}` for fast kernel
reduction. -/
def s0_1 (k i0 : Fin 4) : ZMod 2 := (repVert k i0).chi

def s0_2 (k i0 i1 : Fin 4) : ZMod 2 :=
  let a := repVert k i0
  let b := repVert k i1
  if a.side = b.side then
    if a.idx + 1 = b.idx then a.chi else b.chi
  else
    if !a.side then pairFormula a.idx b.idx else pairFormula b.idx a.idx

def s0_3 (k i0 i1 i2 : Fin 4) : ZMod 2 :=
  (repVert k i0).chi + (repVert k i1).chi + (repVert k i2).chi

def s0_4 (k : Fin 4) : ZMod 2 :=
  pairFormula 0 (k.val : ZMod 8)

lemma s0J_pair_repVert (k i0 i1 : Fin 4) (h : i0 ≠ i1) :
    s0J ({repVert k i0, repVert k i1} : Finset Q16) = s0_2 k i0 i1 := by
  have hz2 : ∀ x : ZMod 8, x + 1 + 1 ≠ x := by decide
  fin_cases i0 <;> fin_cases i1
  · exact absurd rfl h
  · simpa [repVert, s0_2] using s0J_same_side false 0
  · simp [repVert, s0_2, s0J_cross_side]
  · simp [repVert, s0_2, s0J_cross_side]
  · rw [Finset.pair_comm]
    simpa [repVert, s0_2, show (1 : ZMod 8) + 1 ≠ 0 by decide] using s0J_same_side false 0
  · exact absurd rfl h
  · simp [repVert, s0_2, s0J_cross_side]
  · simp [repVert, s0_2, s0J_cross_side]
  · rw [Finset.pair_comm]; simp [repVert, s0_2, s0J_cross_side]
  · rw [Finset.pair_comm]; simp [repVert, s0_2, s0J_cross_side]
  · exact absurd rfl h
  · simp [repVert, s0_2, s0J_same_side]
  · rw [Finset.pair_comm]; simp [repVert, s0_2, s0J_cross_side]
  · rw [Finset.pair_comm]; simp [repVert, s0_2, s0J_cross_side]
  · rw [Finset.pair_comm]; simp [repVert, s0_2, s0J_same_side, hz2]
  · exact absurd rfl h

/-- Fast Finset-free kernel computation of the 96-term mod-2 sum on `baseK1 = sd J`. -/
lemma baseK1_fast_sum96_eq_one :
    ∑ k : Fin 4, ∑ i0 : Fin 4, ∑ i1 : Fin 4, ∑ i2 : Fin 4,
      (if i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 then
        (s0_1 k i0 + s0_2 k i0 i1) * (s0_2 k i0 i1 + s0_3 k i0 i1 i2) *
          (s0_3 k i0 i1 i2 + s0_4 k)
      else 0) = 1 := by
  decide

lemma baseK1_sum96_eq_one :
    ∑ k : Fin 4, ∑ t ∈ triples24,
      (s0J {repVert k t.1} + s0J {repVert k t.1, repVert k t.2.1}) *
      (s0J {repVert k t.1, repVert k t.2.1} + s0J {repVert k t.1, repVert k t.2.1, repVert k t.2.2}) *
      (s0J {repVert k t.1, repVert k t.2.1, repVert k t.2.2} + s0J (tetJ 0 (k.val : ZMod 8))) = 1 := by
  rw [← baseK1_fast_sum96_eq_one]
  apply Finset.sum_congr rfl
  intro k _
  rw [triples24, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i0 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i1 _
  apply Finset.sum_congr rfl
  intro i2 _
  split_ifs with h
  · obtain ⟨h01, h02, h12⟩ := h
    have hv01 : repVert k i0 ≠ repVert k i1 := fun heq => h01 (repVert_inj k heq)
    have hv02 : repVert k i0 ≠ repVert k i2 := fun heq => h02 (repVert_inj k heq)
    have hv12 : repVert k i1 ≠ repVert k i2 := fun heq => h12 (repVert_inj k heq)
    rw [s0J_singleton, s0J_pair_repVert k i0 i1 h01, s0J_triple hv01 hv02 hv12, s0J_tetJ]
    rfl
  · rfl

/-- **Theorem D**: On the base complex `baseK1 = sd J`, `mod2Inv baseK1 s ord = 1` for EVERY
equivariant sign `s` and valid orbit ordering `ord`. -/
theorem mod2Inv_baseK1_eq_one {s : Finset Q16 → ZMod 2} {ord : Finset Q16 → ℕ}
    (hs : IsEquivSign baseK1 s) (hord : IsValidOrd baseK1 ord) :
    mod2Inv baseK1 s ord = 1 := by
  obtain ⟨ord0, hord0_valid, hord0_card⟩ := exists_validOrd_respecting baseK1 Finset.card
    (fun τ _ g => actSet_card (· * ·) mul_one mul_assoc τ g)
  rw [mod2Inv_indep_sign baseK1 s0J_isEquivSign hs hord,
    mod2Inv_indep_ord baseK1 s0J_isEquivSign hord hord0_valid]
  unfold mod2Inv
  change ∑ T ∈ repsJ.biUnion flagsOf, tetTerm s0J ord0 T = 1
  rw [Finset.sum_biUnion]
  · rw [repsJ_eq, Finset.sum_image]
    · rw [← baseK1_sum96_eq_one]
      apply Finset.sum_congr rfl
      intro k _
      have himg := repVert_image k
      rw [← himg, flagsOf_eq_image_triples24 (repVert k) (repVert_inj k),
        Finset.sum_image (triples24_map_injOn (repVert k) (repVert_inj k))]
      apply Finset.sum_congr rfl
      intro ⟨i0, i1, i2⟩ ht
      simp only [triples24, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hv01 : repVert k i0 ≠ repVert k i1 := fun h => ht.1 (repVert_inj k h)
      have hv02 : repVert k i0 ≠ repVert k i2 := fun h => ht.2.1 (repVert_inj k h)
      have hv12 : repVert k i1 ≠ repVert k i2 := fun h => ht.2.2 (repVert_inj k h)
      set τ0 : Finset Q16 := {repVert k i0}
      set τ1 : Finset Q16 := {repVert k i0, repVert k i1}
      set τ2 : Finset Q16 := {repVert k i0, repVert k i1, repVert k i2}
      set σ : Finset Q16 := Finset.univ.image (repVert k)
      have hTmem : ({τ0, τ1, τ2, σ} : Finset (Finset Q16)) ∈ baseK1.tets := by
        change ({τ0, τ1, τ2, σ} : Finset (Finset Q16)) ∈ tetsJ.biUnion flagsOf
        rw [Finset.mem_biUnion]
        refine ⟨σ, by rw [himg]; exact repsJ_sub (mem_repsJ_iff.mpr ⟨k, rfl⟩), ?_⟩
        rw [flagsOf_eq_image_triples24 (repVert k) (repVert_inj k)]
        exact Finset.mem_image.mpr ⟨(i0, i1, i2), by simp [triples24, ht], rfl⟩
      have hmem : ∀ τ ∈ ({τ0, τ1, τ2, σ} : Finset (Finset Q16)), τ ∈ baseK1.verts := fun τ hτ =>
        baseK1.mem_verts_iff.mpr ⟨{τ0, τ1, τ2, σ}, hTmem, hτ⟩
      have hc0 : τ0.card = 1 := Finset.card_singleton _
      have hc1 : τ1.card = 2 := Finset.card_pair hv01
      have hc2 : τ2.card = 3 := by simp [τ2, hv01, hv02, hv12]
      have hc3 : σ.card = 4 := by rw [himg]; exact tetJ_card _ _
      have ho4 : ordered4 ord0 {τ0, τ1, τ2, σ} τ0 τ1 τ2 σ :=
        ⟨rfl,
          hord0_card τ0 (hmem τ0 (by simp)) τ1 (hmem τ1 (by simp)) (by omega),
          hord0_card τ1 (hmem τ1 (by simp)) τ2 (hmem τ2 (by simp)) (by omega),
          hord0_card τ2 (hmem τ2 (by simp)) σ (hmem σ (by simp)) (by omega)⟩
      rw [tetTerm_eq s0J ord0 ho4, himg]
    · intro k₁ _ k₂ _ hEq
      have h2 := (tetJ_injective hEq).2
      have hv := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt (by omega : k₁.val < 8),
        ZMod.val_natCast_of_lt (by omega : k₂.val < 8)] at hv
      exact Fin.ext hv
  · intro σ₁ hσ₁ σ₂ hσ₂ hne
    change Disjoint (flagsOf σ₁) (flagsOf σ₂)
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    have hc1 : σ₁.card = 4 := by obtain ⟨k, rfl⟩ := mem_repsJ_iff.mp hσ₁; exact tetJ_card _ _
    have hc2 : σ₂.card = 4 := by obtain ⟨k, rfl⟩ := mem_repsJ_iff.mp hσ₂; exact tetJ_card _ _
    exact hne (flagsOf_unique_top hc1 hc2 hT1 hT2)

/- ### Section 5: Iterated subdivision, mesh contraction, and final contradiction -/

/-- Vertex type of the `n`-fold barycentric subdivision of `baseK1`. -/
def sdVert : ℕ → Type
  | 0 => Finset Q16
  | n + 1 => Finset (sdVert n)

instance sdVert_decEq : ∀ n, DecidableEq (sdVert n)
  | 0 => inferInstanceAs (DecidableEq (Finset Q16))
  | n + 1 => @Finset.decidableEq (sdVert n) (sdVert_decEq n)

/-- The `n`-fold barycentric subdivision `sd^n (baseK1)`. -/
def sdIter : ∀ n, GComplex (sdVert n)
  | 0 => baseK1
  | n + 1 => (sdIter n).sd

/-- For every `N`, the mod-2 cup-cube invariant of `sdIter N` equals `1` for any equivariant sign
and valid orbit ordering. -/
theorem mod2Inv_sdIter_eq_one (N : ℕ) {s : sdVert N → ZMod 2} {ord : sdVert N → ℕ}
    (hs : IsEquivSign (sdIter N) s) (hord : IsValidOrd (sdIter N) ord) :
    mod2Inv (sdIter N) s ord = 1 := by
  have hex : ∀ n, ∃ (s0 : sdVert n → ZMod 2) (ord0 : sdVert n → ℕ),
      IsEquivSign (sdIter n) s0 ∧ IsValidOrd (sdIter n) ord0 ∧ mod2Inv (sdIter n) s0 ord0 = 1 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨ord0, hord0, _⟩ := exists_validOrd_respecting baseK1 (fun _ => 0) (fun _ _ _ => rfl)
      exact ⟨s0J, ord0, s0J_isEquivSign, hord0, mod2Inv_baseK1_eq_one s0J_isEquivSign hord0⟩
    | succ k ih =>
      obtain ⟨s0, ord0, hs0, hord0, hval⟩ := ih
      obtain ⟨s', ord', hs', hord', heq⟩ := exists_mod2Inv_sd_eq (sdIter k) hs0 hord0
      exact ⟨s', ord', hs', hord', heq.trans hval⟩
  obtain ⟨s0, ord0, hs0, hord0, hval⟩ := hex N
  rw [mod2Inv_indep_sign (sdIter N) hs0 hs hord,
    mod2Inv_indep_ord (sdIter N) hs0 hord hord0, hval]

/-- Mesh bound: every pair of vertices in a tetrahedron of `K` has Euclidean distance `≤ d`. -/
def HasMesh {V : Type} [DecidableEq V] (K : GComplex V) (d : ℝ) : Prop :=
  ∀ σ ∈ K.tets, ∀ u ∈ σ, ∀ v ∈ σ, ‖K.pos u - K.pos v‖ ≤ d

lemma baseK1_hasMesh : HasMesh baseK1 2 := by
  have hnorm : ∀ τ : Finset Q16, ‖baseK1.pos τ‖ ≤ 1 := by
    intro τ
    by_cases hne : τ.Nonempty
    · have hcpos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      change ‖if τ.Nonempty then (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, v.toQuat else 0‖ ≤ 1
      simp only [hne, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le)]
      calc (τ.card : ℝ)⁻¹ * ‖∑ v ∈ τ, v.toQuat‖
          ≤ (τ.card : ℝ)⁻¹ * ∑ v ∈ τ, ‖v.toQuat‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcpos.le)
        _ = (τ.card : ℝ)⁻¹ * ∑ _v ∈ τ, (1 : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun v _ => Q16.toQuat_norm v
        _ = (τ.card : ℝ)⁻¹ * (τ.card : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ hcpos.ne'
    · change ‖if τ.Nonempty then (τ.card : ℝ)⁻¹ • ∑ v ∈ τ, v.toQuat else 0‖ ≤ 1
      simp [hne]
  intro T _ u _ v _
  calc ‖baseK1.pos u - baseK1.pos v‖
      ≤ ‖baseK1.pos u‖ + ‖baseK1.pos v‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hnorm u) (hnorm v)
    _ = 2 := by norm_num

lemma sd_hasMesh {V : Type} [DecidableEq V] (K : GComplex V) {d : ℝ} (hd : 0 ≤ d)
    (h : HasMesh K d) : HasMesh K.sd ((3 / 4 : ℝ) * d) := by
  intro T hT τ₁ hτ₁ τ₂ hτ₂
  obtain ⟨σ, hσ, hTσ⟩ := Finset.mem_biUnion.mp hT
  have hraw := mem_flagsOf_raw.mp hTσ
  have hsmul : ∀ (k : ℕ) (v : Quat), k • v = (k : ℝ) • v := fun k v => by
    induction k with
    | zero => simp
    | succ k ih => simp [add_smul, ih]
  have hsub_bound : ∀ {a b : Finset V}, a.Nonempty → b.Nonempty → a ⊆ b → b ⊆ σ →
      ‖K.sd.pos a - K.sd.pos b‖ ≤ (3 / 4 : ℝ) * d := by
    intro a b hane hbne hab hbσ
    have hv_b : ∀ x ∈ b, ‖K.pos x - K.sd.pos b‖ ≤ (3 / 4 : ℝ) * d := by
      intro x hxb
      have hbpos : (0 : ℝ) < (b.card : ℝ) := Nat.cast_pos.mpr hbne.card_pos
      have hposb : K.sd.pos b = (b.card : ℝ)⁻¹ • ∑ y ∈ b, K.pos y := by
        change (if b.Nonempty then (b.card : ℝ)⁻¹ • ∑ y ∈ b, K.pos y else 0) = _
        simp [hbne]
      have hdiff : K.pos x - K.sd.pos b = (b.card : ℝ)⁻¹ • ∑ y ∈ b, (K.pos x - K.pos y) := by
        rw [hposb, Finset.sum_sub_distrib, Finset.sum_const, hsmul, smul_sub,
          smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul]
      have herase : ∑ y ∈ b, (K.pos x - K.pos y) = ∑ y ∈ b.erase x, (K.pos x - K.pos y) := by
        rw [← Finset.add_sum_erase b (fun y => K.pos x - K.pos y) hxb, sub_self, zero_add]
      have hb1 : 1 ≤ b.card := hbne.card_pos
      have hb4 : b.card ≤ 4 := by rw [← K.tet_card σ hσ]; exact Finset.card_le_card hbσ
      have hfrac : (b.card : ℝ)⁻¹ * ((b.card - 1 : ℕ) : ℝ) ≤ 3 / 4 := by
        interval_cases b.card <;> norm_num
      rw [hdiff, herase, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le)]
      calc (b.card : ℝ)⁻¹ * ‖∑ y ∈ b.erase x, (K.pos x - K.pos y)‖
          ≤ (b.card : ℝ)⁻¹ * ∑ y ∈ b.erase x, ‖K.pos x - K.pos y‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hbpos.le)
        _ ≤ (b.card : ℝ)⁻¹ * ∑ _y ∈ b.erase x, d := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hbpos.le)
            exact Finset.sum_le_sum fun y hy =>
              h σ hσ x (hbσ hxb) y (hbσ (Finset.mem_of_mem_erase hy))
        _ = ((b.card : ℝ)⁻¹ * ((b.card - 1 : ℕ) : ℝ)) * d := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hxb, nsmul_eq_mul, mul_assoc]
        _ ≤ (3 / 4 : ℝ) * d := mul_le_mul_of_nonneg_right hfrac hd
    have hapos : (0 : ℝ) < (a.card : ℝ) := Nat.cast_pos.mpr hane.card_pos
    have hposa : K.sd.pos a = (a.card : ℝ)⁻¹ • ∑ x ∈ a, K.pos x := by
      change (if a.Nonempty then (a.card : ℝ)⁻¹ • ∑ x ∈ a, K.pos x else 0) = _
      simp [hane]
    have hdiff_ab : K.sd.pos a - K.sd.pos b = (a.card : ℝ)⁻¹ • ∑ x ∈ a, (K.pos x - K.sd.pos b) := by
      rw [hposa, Finset.sum_sub_distrib, Finset.sum_const, hsmul, smul_sub,
        smul_smul, inv_mul_cancel₀ hapos.ne', one_smul]
    rw [hdiff_ab, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hapos.le)]
    calc (a.card : ℝ)⁻¹ * ‖∑ x ∈ a, (K.pos x - K.sd.pos b)‖
        ≤ (a.card : ℝ)⁻¹ * ∑ x ∈ a, ‖K.pos x - K.sd.pos b‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hapos.le)
      _ ≤ (a.card : ℝ)⁻¹ * ∑ _x ∈ a, ((3 / 4 : ℝ) * d) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hapos.le)
          exact Finset.sum_le_sum fun x hx => hv_b x (hab hx)
      _ = ((a.card : ℝ)⁻¹ * (a.card : ℝ)) * ((3 / 4 : ℝ) * d) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = (3 / 4 : ℝ) * d := by rw [inv_mul_cancel₀ hapos.ne', one_mul]
  rcases hraw.2.2.2 τ₁ hτ₁ τ₂ hτ₂ with h12 | h21
  · exact hsub_bound (hraw.2.2.1 τ₁ hτ₁) (hraw.2.2.1 τ₂ hτ₂) h12 (hraw.1 τ₂ hτ₂)
  · rw [norm_sub_rev]
    exact hsub_bound (hraw.2.2.1 τ₂ hτ₂) (hraw.2.2.1 τ₁ hτ₁) h21 (hraw.1 τ₁ hτ₁)

lemma sdIter_hasMesh (N : ℕ) : HasMesh (sdIter N) (2 * (3 / 4 : ℝ) ^ N) := by
  induction N with
  | zero =>
    change HasMesh baseK1 (2 * (3 / 4 : ℝ) ^ 0)
    simpa using baseK1_hasMesh
  | succ n ih =>
    change HasMesh (sdIter n).sd (2 * (3 / 4 : ℝ) ^ (n + 1))
    rw [show (2 : ℝ) * (3 / 4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) * (2 * (3 / 4 : ℝ) ^ n) by ring]
    exact sd_hasMesh (sdIter n) (by positivity) ih

/-- Radial projection onto the unit sphere `S³ ⊂ ℝ⁴`. -/
def radialProj (x : Quat) : Quat := ‖x‖⁻¹ • x

lemma radialProj_norm {x : Quat} (hx : x ≠ 0) : ‖radialProj x‖ = 1 := by
  simp [radialProj, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma radialProj_mul (x : Quat) (g : Q16) :
    radialProj (qmul x g.toQuat) = qmul (radialProj x) g.toQuat := by
  simp only [radialProj, qmul_norm, Q16.toQuat_norm, mul_one, qmul_smul_left]

lemma radialProj_lipschitz {x y : Quat} (hx : (1 / 2 : ℝ) ≤ ‖x‖) (hy : (1 / 2 : ℝ) ≤ ‖y‖) :
    ‖radialProj x - radialProj y‖ ≤ 4 * ‖x - y‖ := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hypos : 0 < ‖y‖ := by linarith
  have hdecomp : radialProj x - radialProj y =
      ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    simp only [radialProj, smul_sub, sub_smul]
    abel
  have hterm2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖x‖⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have halg : (‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖ = (‖y‖ - ‖x‖) * ‖x‖⁻¹ := by
      field_simp
    calc |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖
        = |(‖x‖⁻¹ - ‖y‖⁻¹) * ‖y‖| := by rw [abs_mul, abs_of_pos hypos]
      _ = |(‖y‖ - ‖x‖) * ‖x‖⁻¹| := by rw [halg]
      _ = |‖y‖ - ‖x‖| * ‖x‖⁻¹ := by rw [abs_mul, abs_of_pos (inv_pos.mpr hxpos)]
      _ ≤ ‖y - x‖ * ‖x‖⁻¹ :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le y x) (inv_nonneg.mpr hxpos.le)
      _ = ‖x‖⁻¹ * ‖x - y‖ := by rw [norm_sub_rev, mul_comm]
  have hinv : ‖x‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hxpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc ‖radialProj x - radialProj y‖
      = ‖‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := by rw [hdecomp]
    _ ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ := norm_add_le _ _
    _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖x‖⁻¹ * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le)]
        exact add_le_add le_rfl hterm2
    _ = (2 * ‖x‖⁻¹) * ‖x - y‖ := by ring
    _ ≤ 4 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **No compatible `(k, s, δ)` on `S³`**: Combining Theorem D (`I(sd^N K₁) = 1`), mesh
contraction `(3/4)^N → 0`, and the pigeonhole principle on 4 vertices in 3 colors gives a
contradiction. -/
lemma no_color_sign_on_S3 :
    ¬ ∃ (k : Quat → Fin 3) (s : Quat → ZMod 2) (δ : ℝ), 0 < δ ∧
      (∀ q, ‖q‖ = 1 → ∀ g : Q16, k (qmul q g.toQuat) = k q) ∧
      (∀ q, ‖q‖ = 1 → ∀ g : Q16, s (qmul q g.toQuat) = s q + g.chi) ∧
      (∀ q₁ q₂, ‖q₁‖ = 1 → ‖q₂‖ = 1 → ‖q₁ - q₂‖ < δ → k q₁ = k q₂ → s q₁ = s q₂) := by
  rintro ⟨k, s, δ, hδpos, hk_inv, hs_eq, hcompat⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 8 by linarith)
    (show (3 / 4 : ℝ) < 1 by norm_num)
  let K := sdIter N
  have hpos_ge : ∀ v ∈ K.verts, (1 / 2 : ℝ) ≤ ‖K.pos v‖ := by
    intro v hv
    obtain ⟨σ, hσ, hvσ⟩ := K.mem_verts_iff.mp hv
    obtain ⟨m, n, hmn⟩ := K.tet_in_base σ hσ
    exact InTetConv_norm_ge_half (hmn v hvσ)
  have hproj_norm : ∀ v ∈ K.verts, ‖radialProj (K.pos v)‖ = 1 := fun v hv =>
    radialProj_norm (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hpos_ge v hv)))
  let kK : sdVert N → ℕ := fun v => (k (radialProj (K.pos v))).val
  let sK : sdVert N → ZMod 2 := fun v => s (radialProj (K.pos v))
  have hkK_inv : ∀ v ∈ K.verts, ∀ g : Q16, kK (K.act v g) = kK v := by
    intro v hv g
    dsimp only [kK]
    rw [K.pos_act v g, radialProj_mul, hk_inv _ (hproj_norm v hv) g]
  have hsK_eq : IsEquivSign K sK := by
    intro v hv g
    dsimp only [sK]
    rw [K.pos_act v g, radialProj_mul, hs_eq _ (hproj_norm v hv) g]
  obtain ⟨ord, hord_valid, hord_k⟩ := exists_validOrd_respecting K kK hkK_inv
  have hzero : mod2Inv K sK ord = 0 := by
    unfold mod2Inv
    apply Finset.sum_eq_zero
    intro σ hσR
    have hσ : σ ∈ K.tets := K.R_sub hσR
    obtain ⟨v0, v1, v2, v3, ho4⟩ := exists_ordered4 ord (K.tet_card σ hσ) (hord_valid.injOn_tet hσ)
    rw [tetTerm_eq sK ord ho4]
    have hmem : ∀ v ∈ σ, v ∈ K.verts := fun v hv => K.mem_verts_iff.mpr ⟨σ, hσ, hv⟩
    have hv0σ : v0 ∈ σ := by rw [ho4.1]; simp
    have hv1σ : v1 ∈ σ := by rw [ho4.1]; simp
    have hv2σ : v2 ∈ σ := by rw [ho4.1]; simp
    have hv3σ : v3 ∈ σ := by rw [ho4.1]; simp
    have hmono : ∀ u ∈ K.verts, ∀ v ∈ K.verts, ord u < ord v → kK u ≤ kK v := by
      intro u hu v hv huv
      by_contra hlt
      push Not at hlt
      have := hord_k v hv u hu hlt
      omega
    have hk01 : kK v0 ≤ kK v1 := hmono v0 (hmem v0 hv0σ) v1 (hmem v1 hv1σ) ho4.2.1
    have hk12 : kK v1 ≤ kK v2 := hmono v1 (hmem v1 hv1σ) v2 (hmem v2 hv2σ) ho4.2.2.1
    have hk23 : kK v2 ≤ kK v3 := hmono v2 (hmem v2 hv2σ) v3 (hmem v3 hv3σ) ho4.2.2.2
    have hk3lt : kK v3 < 3 := (k (radialProj (K.pos v3))).isLt
    have hsame : ∀ u ∈ σ, ∀ v ∈ σ, kK u = kK v → sK u = sK v := by
      intro u hu v hv hkuv
      have hmesh : ‖K.pos u - K.pos v‖ ≤ 2 * (3 / 4 : ℝ) ^ N := sdIter_hasMesh N σ hσ u hu v hv
      have hlip : ‖radialProj (K.pos u) - radialProj (K.pos v)‖ ≤ 4 * ‖K.pos u - K.pos v‖ :=
        radialProj_lipschitz (hpos_ge u (hmem u hu)) (hpos_ge v (hmem v hv))
      have hdist : ‖radialProj (K.pos u) - radialProj (K.pos v)‖ < δ := by linarith
      exact hcompat _ _ (hproj_norm u (hmem u hu)) (hproj_norm v (hmem v hv)) hdist (Fin.ext hkuv)
    have hpigeon : kK v0 = kK v1 ∨ kK v1 = kK v2 ∨ kK v2 = kK v3 := by omega
    rcases hpigeon with h | h | h
    · rw [hsame v0 hv0σ v1 hv1σ h, zmod2_add_self, zero_mul, zero_mul]
    · rw [hsame v1 hv1σ v2 hv2σ h, zmod2_add_self, mul_zero, zero_mul]
    · rw [hsame v2 hv2σ v3 hv3σ h, zmod2_add_self, mul_zero]
  have hone : mod2Inv K sK ord = 1 := mod2Inv_sdIter_eq_one N hsK_eq hord_valid
  have h01 : (0 : ZMod 2) = 1 := hzero.symm.trans hone
  exact absurd h01 (by decide)

end InscribedRectangleProof

/-- **Vaughan's Inscribed Rectangle Theorem (1977):** every Jordan curve `γ : Circle → ℝ²`
admits at least one inscribed rectangle. -/
public theorem InscribedRectangleProof.exists_inscribed_rectangle_proof
    (γ : Circle → ℝ²) (hγ : IsEmbedding γ) :
    ∃ t₁ t₂ t₃ t₄ r, InscribedSquare.IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r := by
  by_contra hno
  push Not at hno
  exact InscribedRectangleProof.no_color_sign_on_S3
    (InscribedRectangleProof.exists_color_sign_on_S3 hγ hno)
