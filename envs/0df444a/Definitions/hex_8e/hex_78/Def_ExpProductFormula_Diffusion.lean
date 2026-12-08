-- Prove2me | Definitions.hex_8e.hex_78.Def_ExpProductFormula_Diffusion
-- name    : ExpProductFormula_Diffusion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:12.722562+00:00
-- url     : https://prove2.me/theorems/8e7896e4-bb63-53a8-8059-39621691f763
-- title:
--   The operators A = −(1/2)Δ and B = V(q) of the diffusion equation (146)
-- statement:
--   Definitions of Eq. (146) (p. 18): on real functions on $\mathbb R^d$, $A g=-\tfrac12\Delta g$ with $\Delta$ Mathlib's Laplacian (trace of the Hessian) and $Bg=Vg$, multiplication by the potential $V$.
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (146)–(147), p. 18

import Mathlib

set_option autoImplicit false

/-!
# The operators of the diffusion equation

Hatano and Suzuki, arXiv:math-ph/0506007v1, Eqs. (146)–(147), p. 18: `A = −(1/2)Δ` and
`B = V(q)` (multiplication by the potential), acting on real functions on `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`); `Δ` is Mathlib's Laplacian `Laplacian.laplacian` (trace of the Hessian, instance `InnerProductSpace.instLaplacian`).
-/

noncomputable section

namespace ExpProductFormula

variable {d : ℕ}

/-- `A g = −(1/2) Δg` (Eq. (146)). -/
def diffA (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun q => -(1 / 2) * Laplacian.laplacian g q

/-- `B g = V g`, multiplication by the potential `V` (Eq. (146)). -/
def diffB (V g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun q => V q * g q

end ExpProductFormula


