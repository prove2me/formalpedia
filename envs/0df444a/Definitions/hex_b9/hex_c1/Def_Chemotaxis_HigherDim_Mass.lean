-- Prove2me | Definitions.hex_b9.hex_c1.Def_Chemotaxis_HigherDim_Mass
-- name    : Chemotaxis_HigherDim_Mass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:38.862915+00:00
-- url     : https://prove2.me/theorems/b9c15141-a6ad-5f92-bdf7-1735b5a0b282
-- title:
--   Closure divergence and chemotactic flux
-- statement:
--   For $\Omega\subseteq\mathbb R^n$ and a vector field $F$ on $\mathbb R^n$, the closure divergence takes the trace of the Fréchet derivative within $\overline\Omega$ in the standard coordinate basis $(e_i)$. The flux uses the gradient represented by the scalar derivative within the same set.
--
--   $$\operatorname{div}_{\overline\Omega}F(x)=\sum_{i=1}^{n}\bigl(D_{\overline\Omega}F(x)e_i\bigr)_i,\qquad J(x)=u(x)^m(1+v(x))^{-\beta}\nabla_{\overline\Omega}v(x).$$
--
--   These definitions specify the chemotactic flux without its sensitivity prefactor and the divergence operator used to express its contribution to the density balance with derivatives taken within the closure.
-- source:
--   Chemotaxis/HigherDim/Mass.lean, lines 36-101, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c4.hex_6d.Def_Chemotaxis_HigherDim_SmallSup
import Definitions.hex_9c.hex_2d.Def_Chemotaxis_HigherDim_Solution
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- The divergence formed with derivatives within the closure. -/
noncomputable def divC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderivWithin ℝ F (closure Ω) x (EuclideanSpace.single i 1)) i
/-- The chemotactic flux constructed using the closure gradient. -/
noncomputable def fluxC {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : Parameters) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  u x ^ P.m • ((1 + v x) ^ (-P.β) • gradC Ω v x)
end Chemotaxis.HigherDim
end


