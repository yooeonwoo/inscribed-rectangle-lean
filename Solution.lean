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
public import InscribedRectangle.Proof

@[expose] public section

open Topology
open scoped EuclideanGeometry

namespace InscribedSquare

/--
**Vaughan's Inscribed Rectangle Theorem (1977):** every Jordan curve in $\mathbb{R}^2$ admits at
least one inscribed rectangle.
-/
theorem exists_inscribed_rectangle (γ : Circle → ℝ²) (hγ : IsEmbedding γ) :
    ∃ t₁ t₂ t₃ t₄ r, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r :=
  InscribedRectangleProof.exists_inscribed_rectangle_proof γ hγ

end InscribedSquare
