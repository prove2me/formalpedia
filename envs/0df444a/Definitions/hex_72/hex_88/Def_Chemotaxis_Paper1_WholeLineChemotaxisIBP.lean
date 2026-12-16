-- Prove2me | Definitions.hex_72.hex_88.Def_Chemotaxis_Paper1_WholeLineChemotaxisIBP
-- name    : Chemotaxis_Paper1_WholeLineChemotaxisIBP
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:50:00.321511+00:00
-- url     : https://prove2.me/theorems/72888224-dce8-51e9-8b39-d01372bd829f
-- title:
--   Whole-line integration by parts with derivatives on the opposing supports
-- statement:
--   Let $\phi,\phi_1,g,g_1$ be real-valued functions on $\mathbb R$. At every point in the closed support of $g$, assume that $\phi$ is differentiable with derivative $\phi_1$. At every point in the closed support of $\phi$, assume that $g$ is differentiable with derivative $g_1$. If $\phi g_1$ and $\phi_1g$ are integrable on $\mathbb R$ and $\phi g$ tends to zero at both $-\infty$ and $+\infty$, then
--   $$
--   \int_{\mathbb R}\phi(x)g_1(x)\,dx=-\int_{\mathbb R}\phi_1(x)g(x)\,dx.
--   $$
--
--   The identity transfers the derivative from $g$ to $\phi$ in a whole-line chemotaxis integral. The product limits eliminate the boundary contribution, and the derivative assumptions are restricted to the respective closed supports.
-- source:
--   Chemotaxis/Paper1/WholeLineChemotaxisIBP.lean, lines 13-30, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLine_chemotaxis_postIBP_with_derivatives
    (φ φx g gx : ℝ → ℝ)
    (hφ_deriv : ∀ x ∈ tsupport g, HasDerivAt φ (φx x) x)
    (hg_deriv : ∀ x ∈ tsupport φ, HasDerivAt g (gx x) x)
    (hlhs_int : Integrable (fun x : ℝ => φ x * gx x))
    (hrhs_int : Integrable (fun x : ℝ => φx x * g x))
    (hdecay_bot : Tendsto (fun x : ℝ => φ x * g x) atBot (𝓝 0))
    (hdecay_top : Tendsto (fun x : ℝ => φ x * g x) atTop (𝓝 0)) :
    (∫ x : ℝ, φ x * gx x) = -∫ x : ℝ, φx x * g x := by
  have hIBP := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (A := ℝ) (u := φ) (v := g) (u' := φx) (v' := gx)
    (a' := (0 : ℝ)) (b' := (0 : ℝ))
    hφ_deriv hg_deriv
    (by simpa [Pi.mul_def] using hlhs_int)
    (by simpa [Pi.mul_def] using hrhs_int)
    (by simpa [Pi.mul_def] using hdecay_bot)
    (by simpa [Pi.mul_def] using hdecay_top)
  simpa [Pi.mul_def] using hIBP
end Chemotaxis.Paper1
end
end


