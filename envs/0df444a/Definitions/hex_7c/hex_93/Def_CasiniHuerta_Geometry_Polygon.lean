-- Prove2me | Definitions.hex_7c.hex_93.Def_CasiniHuerta_Geometry_Polygon
-- name    : CasiniHuerta_Geometry_Polygon
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:20.879789+00:00
-- url     : https://prove2.me/theorems/7c93d939-d075-5738-b678-15029b3bca0b
-- title:
--   Simple polygons and their interior vertex angles
-- statement:
--   1. A closed set $P\subseteq\mathbb R^2$ is the region bounded by the **simple polygon** with vertices $v_0,\dots,v_{n-1}$ (cyclic order, $n\ge3$, pairwise distinct) if the edges $[v_i, v_{i+1}]$ (indices mod $n$) meet only when consecutive, and then only at their common vertex, and $P$ is compact, equals the closure of its interior, and has the union of the edges as its frontier.
--   2. $P$ has **interior angle** $\theta$ at a point $p$ if near $p$ it coincides with a closed circular sector of opening $\theta$ and apex $p$: for some $r>0$ and direction $\varphi$,
--   $$P\cap\bar B(p,r) = \{p + t(\cos\psi,\sin\psi) : 0\le t\le r,\ \varphi\le\psi\le\varphi+\theta\}.$$
--   Angles larger than $\pi$ are reflex vertices.
--
--   These are the polygonal sets $V$ and vertex angles $x_i$ of Section 4.2, Eqs. (34)–(36).
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), pp. 7–8 (PDF 7–8), Section 4.2, Eqs. (34)–(35)

import Mathlib

namespace CasiniHuerta.Geometry

/-- `P ⊆ ℝ²` is the closed region bounded by the simple closed polygon with vertices
`v 0, v 1, …, v (n-1)` (in cyclic order), as used in arXiv:0812.1773v2, Section 4.2, pp. 7–8:
`n ≥ 3` distinct vertices; the edges `[v i, v (i+1)]` (indices mod `n`) meet only when consecutive,
and then only at their common vertex; `P` is compact, is the closure of its interior, and its
frontier is the union of the edges. -/
def IsSimplePolygon (n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  3 ≤ n ∧ Function.Injective v ∧
  (∀ i j : Fin n, i ≠ j →
    segment ℝ (v i) (v (finRotate n i)) ∩ segment ℝ (v j) (v (finRotate n j)) ⊆
      ({v j} ∩ {v (finRotate n i)}) ∪ ({v i} ∩ {v (finRotate n j)})) ∧
  IsCompact P ∧ P = closure (interior P) ∧
  frontier P = ⋃ i : Fin n, segment ℝ (v i) (v (finRotate n i))

/-- `P` has interior angle `θ` at the point `p`: near `p`, `P` coincides with a closed circular
sector of opening `θ` with apex `p`, i.e. for some `r > 0` and direction `φ`,
`P ∩ B̄(p, r) = {p + t (cos ψ, sin ψ) : 0 ≤ t ≤ r, φ ≤ ψ ≤ φ + θ}`. This is the vertex angle
`x_i` of arXiv:0812.1773v2, Eq. (35), p. 8 (angles above `π` are reflex vertices). -/
def HasInteriorAngle (P : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) : Prop :=
  ∃ r > 0, ∃ φ : ℝ, P ∩ Metric.closedBall p r =
    {q | ∃ t ∈ Set.Icc 0 r, ∃ ψ ∈ Set.Icc φ (φ + θ), q = p + t • !₂[Real.cos ψ, Real.sin ψ]}

end CasiniHuerta.Geometry


