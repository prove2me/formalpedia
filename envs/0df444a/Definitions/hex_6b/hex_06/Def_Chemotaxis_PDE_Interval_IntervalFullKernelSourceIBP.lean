-- Prove2me | Definitions.hex_6b.hex_06.Def_Chemotaxis_PDE_Interval_IntervalFullKernelSourceIBP
-- name    : Chemotaxis_PDE_Interval_IntervalFullKernelSourceIBP
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:20:54.744518+00:00
-- url     : https://prove2.me/theorems/6b068d67-967f-559d-9f35-7b6ba38a5c1a
-- title:
--   Right endpoint vanishing of the conjugate heat kernel
-- statement:
--   For every $t>0$ and every $x\in\mathbb R$, the signed periodized image kernel $\widetilde K$, formed by subtracting the reflected heat images from the direct heat images, vanishes at the right endpoint in its source variable.
--   $$
--   \widetilde K(t,x,1)=0.
--   $$
--
--   This identity cancels the right endpoint term in integration by parts with respect to the source variable.
-- source:
--   Chemotaxis/PDE/Interval/IntervalFullKernelSourceIBP.lean, lines 38-55, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_80.Def_Chemotaxis_PDE_Interval_IntervalFullKernelInitialIBP
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open scoped Topology
namespace Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomain
/-- **Boundary cancellation: `K̃(t,x,1) = 0`.**  At `y = 1` the two lattice
families `{x − 1 + 2k}` and `{x + 1 + 2k}` are related by the index shift
`k ↦ k + 1`, so the signed sum telescopes to zero. -/
theorem conjugateKernel_at_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    intervalNeumannConjugateKernel t x 1 = 0 := by
  rw [intervalNeumannConjugateKernel]
  have hsum_neg : Summable (fun k : ℤ => heatKernel t (x - 1 + 2 * (k : ℝ))) :=
    latticeGaussianSummable ht (x - 1)
  have hsum_pos : Summable (fun k : ℤ => heatKernel t (x + 1 + 2 * (k : ℝ))) :=
    latticeGaussianSummable ht (x + 1)
  rw [Summable.tsum_add hsum_neg.neg hsum_pos, tsum_neg]
  suffices h : (∑' k : ℤ, heatKernel t (x + 1 + 2 * (k : ℝ))) =
      ∑' k : ℤ, heatKernel t (x - 1 + 2 * (k : ℝ)) by linarith
  set f : ℤ → ℝ := fun k => heatKernel t (x - 1 + 2 * (k : ℝ)) with hf
  have hfun : (fun k : ℤ => heatKernel t (x + 1 + 2 * (k : ℝ))) = f ∘ (· + 1) := by
    funext k; simp only [hf, Function.comp]; congr 1; push_cast; ring
  rw [hfun, show tsum (f ∘ (· + 1)) = ∑' k : ℤ, f (k + 1) from rfl]
  exact (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) f)
end Chemotaxis.IntervalNeumannFullKernel
end


