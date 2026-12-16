-- Prove2me | Definitions.hex_c4.hex_6d.Def_Chemotaxis_HigherDim_SmallSup
-- name    : Chemotaxis_HigherDim_SmallSup
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:22.283429+00:00
-- url     : https://prove2.me/theorems/c46d9b20-b136-5869-bda2-ba206f17b8ac
-- title:
--   Closure differential operators and regularized sign field
-- statement:
--   For $\Omega\subseteq\mathbb R^n$ and a scalar function $w$ on $\mathbb R^n$, the closure gradient is the Euclidean Riesz representative of the Fréchet derivative within $\overline\Omega$. The closure Laplacian takes the trace of the within derivative of that gradient. With the regularized sign factor $s_\varepsilon(r)=r/\sqrt{r^2+\varepsilon^2}$, the corresponding vector field is
--
--   $$\Delta_{\overline\Omega}w(x)=\sum_{i=1}^{n}\bigl(D_{\overline\Omega}(\nabla_{\overline\Omega}w)(x)e_i\bigr)_i,\qquad s_\varepsilon(w(x))\nabla_{\overline\Omega}w(x).$$
--
--   The Laplacian formula is used to express the interior Laplacian up to the boundary with the appropriate regularity. The vector field supplies a regularized sign multiplier for the gradient in the same closure calculus.
-- source:
--   Chemotaxis/HigherDim/SmallSup.lean, lines 55-284, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- Smooth regularization of the sign function. -/
 noncomputable def regSign (ε t : ℝ) : ℝ :=
  t / Real.sqrt (t ^ 2 + ε ^ 2)
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {Ω : Set (E n)} {φ w : E n → ℝ}
/-- The gradient defined by the derivative within the closure. -/
noncomputable def gradC (Ω : Set (E n)) (w : E n → ℝ) (x : E n) : E n :=
  (InnerProductSpace.toDual ℝ (E n)).symm (fderivWithin ℝ w (closure Ω) x)
/-- A continuous-on-the-closure extension of the Laplacian on the interior. -/
noncomputable def lapC (Ω : Set (E n)) (w : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin n,
    (fderivWithin ℝ (gradC Ω w) (closure Ω) x (EuclideanSpace.basisFun (Fin n) ℝ i)) i
/-- The regularized-sign vector field using the closure gradient. -/
noncomputable def signedGrad (Ω : Set (E n)) (w : E n → ℝ)
    (ε : ℝ) (x : E n) : E n :=
  regSign ε (w x) • gradC Ω w x
end Chemotaxis.HigherDim
end


