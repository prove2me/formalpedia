-- Prove2me | Definitions.hex_63.hex_10.Def_Chemotaxis_HigherDim_ReflectionTrace
-- name    : Chemotaxis_HigherDim_ReflectionTrace
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:22.586845+00:00
-- url     : https://prove2.me/theorems/6310bfdc-b885-5a62-a428-819123283b01
-- title:
--   Exponentially weighted quadratic doubling penalty
-- statement:
--   For real parameters $A$, $\lambda$ and $D$, a scalar function $\phi$ on $\mathbb R^n$, and points $x,y\in\mathbb R^n$, define the quadratic modulus at a real argument $r$ and the associated two-point penalty by
--
--   $$\omega_D(r)=r-\frac{r^2}{4D},\qquad A\,\omega_D(\|x-y\|)\exp\!\bigl(\lambda(\phi(x)+\phi(y))\bigr).$$
--
--   The penalty is the two-point comparison term in the Lipschitz doubling argument, with a quadratic correction in the separation and a symmetric spatial weight.
-- source:
--   Chemotaxis/HigherDim/ReflectionTrace.lean, lines 23-29, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim
/-- The quadratic modulus used in the Lipschitz doubling argument. -/
noncomputable def lipModulus (D r : ℝ) : ℝ := r - r ^ 2 / (4 * D)
/-- The exponentially weighted quadratic doubling penalty. -/
noncomputable def lipPen {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (A lam D : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A * (lipModulus D ‖x - y‖ * Real.exp (lam * (φ x + φ y)))
end Chemotaxis.HigherDim
end


