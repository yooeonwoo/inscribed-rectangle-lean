# Vaughan's Inscribed Rectangle Theorem in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization of Herbert Vaughan's theorem (1977), matching `InscribedSquare.exists_inscribed_rectangle` from `google-deepmind/formal-conjectures`: every continuous Jordan curve $\gamma : S^1 \hookrightarrow \mathbb{R}^2$ (`IsEmbedding γ`) admits an inscribed rectangle.

## Proof Architecture (Self-Contained, Zero Homology Library or Jordan Curve Theorem)

1. **Vaughan's capped map $\mathbb{R}P^2 \hookrightarrow \mathbb{R}^3$:** Assuming no inscribed rectangle exists, glue Vaughan's midpoint-and-distance map on the Möbius strip of unordered pairs on $S^1$ (`{|z| ≤ 1/2} ⊂ S²`) to a cone in the lower half-space (`{|z| ≥ 1/2}`), obtaining a continuous map $h : S^2 \to \mathbb{R}^3$ with $h(-p) = h(p)$ and $h(p) = h(q) \implies p = \pm q$.
2. **$Q_{16}$-equivariant map $S^3 \to S^2$:** Using the orthonormal quaternion frame $(q i q^{-1}, q j q^{-1})$ for $q \in S^3$, define $f(q) = \frac{h(u(q)) - h(v(q))}{\|h(u(q)) - h(v(q))\|} : S^3 \to S^2$ satisfying $f(q \cdot g) = (-1)^{\chi(g)} f(q)$ for the generalized quaternion group $Q_{16}$ of order 16 and character $\chi : Q_{16} \to \mathbb{Z}/2$ with kernel $Q_8$.
3. **Combinatorial mod-2 cup-cube obstruction:** Extract a $Q_{16}$-invariant 3-coloring $k : S^3 \to \mathrm{Fin}\,3$ and $\chi$-equivariant sign $s : S^3 \to \mathbb{Z}/2$ that agrees on nearby equal-color points. On $Q_{16}$-equivariant 3D simplicial pseudomanifolds, the mod-2 cup-cube sum $I(K, s, \mathrm{ord}) \in \mathbb{Z}/2$ is proved invariant under sign change (Theorem A), orbit reordering (Theorem B), and barycentric subdivision (Theorem C), equals $1$ on the 96-orbit base complex $\mathrm{sd}(C_8 * C_8')$ (Theorem D), and vanishes on $\mathrm{sd}^N(\mathrm{sd}(C_8 * C_8'))$ for large $N$ by mesh contraction and the pigeonhole principle on 4 vertices in 3 colors — contradiction.

## References

- Herbert Vaughan (1977), unpublished proof (presented in M. Meyerson, *Balancing acts*, Topology Proc. 6 (1981), 59–75, and B. Matschke, *A survey on the square peg problem*, Notices of the AMS 61(4) (2014), 346–352, DOI: `10.1090/noti1100`).
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/InscribedSquare.lean`.
