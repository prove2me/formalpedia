-- Prove2me | Definitions.hex_13.hex_7e.Def_Chemotaxis_Paper2_IntervalChiNegH1EnergyDeriv
-- name    : Chemotaxis_Paper2_IntervalChiNegH1EnergyDeriv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:49.074925+00:00
-- url     : https://prove2.me/theorems/137ee3ac-bb83-5c92-a2ee-99d4047c8bdb
-- title:
--   Neumann cosine coefficients of the interval Laplacian
-- statement:
--   For a time slice $u(t,\cdot)$, define $\widehat u_k(t)$ as its $k$th cosine coefficient on $[0,1]$. For a classical slice with $C^2$ regularity on the closed interval and first spatial derivative tending to zero at both endpoints, the auxiliary coefficient identity is
--
--   $$
--   \widehat{(u_{xx})}_k(t)=-\lambda_k\widehat u_k(t),\qquad \lambda_k=(k\pi)^2,\qquad k\in\mathbb N_0.
--   $$
--
--   This diagonalizes the diffusion term in the cosine expansion, including the zero mode, whose Laplacian coefficient vanishes under the homogeneous Neumann conditions.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegH1EnergyDeriv.lean, lines 92-130, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
noncomputable section
open scoped BigOperators Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomain)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
open Chemotaxis.IntervalEllipticCharacterization (intervalCosineLaplacianCoeff_eq_of_contDiffOn)
namespace Chemotaxis.Paper2.IntervalChiNegH1EnergyDeriv
/-- The spectral cosine coefficient `û_k(τ) = cosineCoeffs (lift (u τ)) k`. -/
def uhat (u : ℝ → intervalDomainPoint → ℝ) (τ : ℝ) (k : ℕ) : ℝ :=
  cosineCoeffs (intervalDomainLift (u τ)) k
/-- **Eigenfunction Laplacian coefficient identity** `cosineCoeffs(u_xx)_k = −λ_k·û_k`.
For the spatial slice `g = lift (u τ)`, the closed-`Icc` `C²` (record conj. 7) +
endpoint Neumann (tendsto + value `0`) give, via the landed
`intervalCosineLaplacianCoeff_eq_of_contDiffOn`, `cosineCoeffs(∂ₓ²g)_k = −λ_k·û_k`
for `k ≥ 1` (the `k=0` mode `cosineCoeffs(∂ₓ²g)_0 = ∂ₓg|₀¹ = 0 = −λ_0·û_0`).  DERIVED.
This is the per-mode `−Σλ²û²` engine of the H¹ identity. -/
theorem lapCoeff_eq_neg_lam_coeff {u : ℝ → intervalDomainPoint → ℝ} {τ : ℝ} (k : ℕ)
    (hg : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0 : ℝ) 1))
    (htend0 : Filter.Tendsto (deriv (intervalDomainLift (u τ)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (htend1 : Filter.Tendsto (deriv (intervalDomainLift (u τ)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hbc0 : deriv (intervalDomainLift (u τ)) 0 = 0)
    (hbc1 : deriv (intervalDomainLift (u τ)) 1 = 0) :
    cosineCoeffs (fun y => deriv (fun z => deriv (intervalDomainLift (u τ)) z) y) k
      = -(unitIntervalCosineEigenvalue k) * uhat u τ k := by
  have hibp := intervalCosineLaplacianCoeff_eq_of_contDiffOn
    k hg htend0 htend1 hbc0 hbc1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- `k = 0`: both `cosineCoeffs` use the `c(0)=1` factor; `λ_0 = 0`.
    rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_zero_eq_integral,
      uhat, Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_zero_eq_integral]
    simp only [unitIntervalCosineEigenvalue, Nat.cast_zero, zero_mul] at hibp ⊢
    simp only [Real.cos_zero, one_mul] at hibp
    simpa using hibp
  · have hkne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_pos_eq_integral hkne,
      uhat, Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_pos_eq_integral hkne,
      hibp, unitIntervalCosineEigenvalue]
    ring
end Chemotaxis.Paper2.IntervalChiNegH1EnergyDeriv
end
end


