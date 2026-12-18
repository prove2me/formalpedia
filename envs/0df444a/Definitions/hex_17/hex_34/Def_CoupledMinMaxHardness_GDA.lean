-- Prove2me | Definitions.hex_17.hex_34.Def_CoupledMinMaxHardness_GDA
-- name    : CoupledMinMaxHardness_GDA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:26.67737+00:00
-- url     : https://prove2.me/theorems/17345d51-0412-5177-8428-cc5352a46433
-- title:
--   Section 2.1.1 and Problem 3 — the separately projected GDA map and its approximate fixed points
-- statement:
--   The gradient descent-ascent update (p. 10) is $F^\nu_{GDA}(x,y)=\big(\Pi_{K_1^\nu(y)}(x-\nabla_xf(x,y)),\ \Pi_{K_2^\nu(x)}(y+\nabla_yf(x,y))\big)$. Its Euclidean residual is $\|(x,y)-F^\nu_{GDA}(x,y)\|$ and its infinity-norm residual is $\|(x,y)-F^\nu_{GDA}(x,y)\|_\infty$.
--
--   An **$\alpha$-approximate fixed point** (Problem 3, GDAFixedPoint, p. 11) is $(x^\star,y^\star)\in[0,1]^{2d}$ with $g_i(x^\star,y^\star)\le\nu$ for $i\in\{1,2\}$ and $\|(x^\star,y^\star)-F^\nu_{GDA}(x^\star,y^\star)\|\le\alpha$. At such a point both slices contain the current point, so both projections are onto nonempty closed convex sets.
-- source:
--   arXiv:2411.03248v3, Section 2.1.1 and Problem 3, pp. 10-11

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- The **gradient descent-ascent update** with separate projections (Bernasconi, Castiglioni, Celli
and Farina, arXiv:2411.03248v3, Section 2.1.1, p. 10):
`F^ν_GDA(x, y) = (Π_{K₁^ν(y)}(x − ∇ₓf(x, y)), Π_{K₂^ν(x)}(y + ∇_y f(x, y)))`. -/
noncomputable def gdaMap {d : ℕ} (M : MMFun d) (g1 g2 : List (BPiece d)) (ν : ℝ)
    (x y : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (proj (K1 g1 ν y) (x - M.gx x y), proj (K2 g2 ν x) (y + M.gy x y))

/-- The Euclidean fixed-point residual `∥(x, y) − F^ν_GDA(x, y)∥`. -/
noncomputable def gdaResidual {d : ℕ} (M : MMFun d) (g1 g2 : List (BPiece d)) (ν : ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  nrm2 (x - (gdaMap M g1 g2 ν x y).1) (y - (gdaMap M g1 g2 ν x y).2)

/-- The infinity-norm fixed-point residual `∥(x, y) − F^ν_GDA(x, y)∥∞` (Lemma 3.5, p. 18). -/
noncomputable def gdaResidualInf {d : ℕ} (M : MMFun d) (g1 g2 : List (BPiece d)) (ν : ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  max (infNorm (x - (gdaMap M g1 g2 ν x y).1)) (infNorm (y - (gdaMap M g1 g2 ν x y).2))

/-- An **`α`-approximate fixed point of GDA** (Problem 3, GDAFixedPoint, p. 11):
`(x⋆, y⋆) ∈ [0,1]^{2d}` with `gᵢ(x⋆, y⋆) ≤ ν` for `i ∈ {1, 2}` and
`∥(x⋆, y⋆) − F^ν_GDA(x⋆, y⋆)∥ ≤ α`. -/
def IsGDAFixed {d : ℕ} (M : MMFun d) (g1 g2 : List (BPiece d)) (ν α : ℝ)
    (x y : Fin d → ℝ) : Prop :=
  x ∈ cube d ∧ y ∈ cube d ∧ gval g1 x y ≤ ν ∧ gval g2 x y ≤ ν ∧ gdaResidual M g1 g2 ν x y ≤ α

end CoupledMinMaxHardness


