-- Prove2me | Definitions.hex_1c.hex_b0.Def_Chemotaxis_PDE_Interval_AnalyticSemigroupGen
-- name    : Chemotaxis_PDE_Interval_AnalyticSemigroupGen
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:28:57.285997+00:00
-- url     : https://prove2.me/theorems/1cb01d57-e8b4-5019-b49c-b4fdb4e24bc0
-- title:
--   Diagonal heat multiplier for the shifted Neumann Laplacian
-- statement:
--   Let $\lambda_n^{(\omega)}$ denote the $n$th eigenvalue of $-\Delta_N+\omega$, where $\Delta_N$ is the Laplacian with homogeneous Neumann boundary conditions. For real $\omega,t$, a complex coefficient sequence $a=(a_n)_{n\ge0}$, and $n\in\mathbb N$, the heat multiplier is defined by
--   $$
--   (H_\omega(t)a)_n=e^{-t\lambda_n^{(\omega)}}a_n.
--   $$
--
--   This definition specifies real-time heat evolution at the level of individual spectral coefficients without imposing a time sign restriction or asserting convergence of a spectral expansion.
-- source:
--   Chemotaxis/PDE/Interval/AnalyticSemigroupGen.lean, lines 36-38, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5b.hex_f5.Def_Chemotaxis_PDE_Interval_ResolventEstimate
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.PDE.AnalyticSemigroupGen
open Chemotaxis.Paper3
open Chemotaxis.PDE.ResolventEstimate
open scoped ENNReal lp
/-- Real-time diagonal heat multiplier for `A = -Δ_N + ω`. -/
def shiftedNeumannHeatCoeff (ω t : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-(shiftedNeumannEigenvalue ω n * t)) : ℂ) * a n
end Chemotaxis.PDE.AnalyticSemigroupGen
end
end


