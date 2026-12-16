-- Prove2me | Definitions.hex_b2.hex_d8.Def_Chemotaxis_Paper2_IntervalPicardIterateRestart
-- name    : Chemotaxis_Paper2_IntervalPicardIterateRestart
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:50:59.261868+00:00
-- url     : https://prove2.me/theorems/b2d8e292-9d9f-52c9-ac48-d2728fb7497c
-- title:
--   Spectral form of the logistic Picard update
-- statement:
--   When $\chi_0=0$, the chemotactic flux term vanishes and the mild map on $[0,1]$ consists of the homogeneous Neumann heat evolution and the Duhamel integral of the logistic reaction. A Neumann heat value with initial cosine coefficients $a_k$ is the cosine series with coefficients $e^{-t\lambda_k}a_k$, where $\lambda_k=(k\pi)^2$. An auxiliary coefficient identity states that each cosine coefficient of a series with absolutely summable coefficients recovers the corresponding series coefficient. The spectral coefficient for a successor iterate is defined by
--
--   $$
--   a_{n+1,k}(t)=e^{-t\lambda_k}\widehat u_{0,k}+\int_0^t e^{-(t-s)\lambda_k}\widehat{F(v_n(s,\cdot))}_k\,ds.
--   $$
--
--   This definition separates the initial datum and the preceding iterate's logistic forcing mode by mode. The auxiliary identities identify the spectral forms of the homogeneous term and of absolutely convergent cosine series.
-- source:
--   Chemotaxis/Paper2/IntervalPicardIterateRestart.lean, lines 85-218, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c7.hex_37.Def_Chemotaxis_Paper2_IntervalMildPicard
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
open Chemotaxis.Paper2
open MeasureTheory Filter Topology
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator cosineCoeffs)
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalGradientDuhamelMap (intervalGradientDuhamelMap logisticLifted)
open Chemotaxis.IntervalMildPicard (picardIter)
open Chemotaxis.IntervalDuhamelClosedC2 (duhamelSpectralCoeff DuhamelSourceTimeC1)
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
noncomputable section
namespace Chemotaxis.IntervalPicardIterateRestart
/-- The eigenvalue used throughout (matches `unitIntervalCosineEigenvalue` and
`restartDuhamelCoeff`). -/
local notation "λ_" n => unitIntervalCosineEigenvalue n
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- With `p.χ₀ = 0` the chemotaxis flux term vanishes and the gradient-Duhamel
map is the homogeneous propagator plus the logistic-source Duhamel integral. -/
theorem intervalGradientDuhamelMap_eq_of_chi0_zero
    (p : CM2Params) (hχ0 : p.χ₀ = 0)
    (u₀ : intervalDomainPoint → ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : intervalDomainPoint) :
    intervalGradientDuhamelMap p u₀ u t x
      = intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
        + ∫ s in (0:ℝ)..t,
            intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1 := by
  unfold intervalGradientDuhamelMap
  rw [hχ0]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem cosineCoeffs_of_l1_cosineSeries
    {c : ℕ → ℝ} (hc : Summable (fun k => |c k|)) (n : ℕ) :
    cosineCoeffs (fun x => ∑' k, c k * cosineMode k x) n = c n := by
  rw [cosineCoeffs_eq_factor_mul_integral]
  -- The summand family.
  set F : ℕ → ℝ → ℝ := fun k x =>
    Real.cos ((n : ℝ) * Real.pi * x) * (c k * cosineMode k x) with hF
  have hpt : ∀ x : ℝ,
      Real.cos ((n : ℝ) * Real.pi * x) * (∑' k, c k * cosineMode k x)
        = ∑' k, F k x := by
    intro x
    rw [← tsum_mul_left]
  have hF_cont : ∀ k, Continuous (F k) := by
    intro k
    simp only [hF, cosineMode]
    fun_prop
  have hF_int : ∀ k,
      Integrable (F k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    exact ((hF_cont k).integrableOn_Icc (μ := volume)).mono_set
      Set.Ioc_subset_Icc_self
  have hF_bound : ∀ k x, ‖F k x‖ ≤ |c k| := by
    intro k x
    simp only [hF, cosineMode, Real.norm_eq_abs]
    rw [abs_mul, abs_mul]
    have hc1 : |Real.cos ((n : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |Real.cos ((k : ℝ) * Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.cos ((n : ℝ) * Real.pi * x)| * (|c k| * |Real.cos ((k : ℝ) * Real.pi * x)|)
        ≤ 1 * (|c k| * 1) := by
          apply mul_le_mul hc1 _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)
      _ = |c k| := by ring
  have hF_sum : Summable (fun k =>
      ∫ x, ‖F k x‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun x => norm_nonneg _) ?_ hc
    intro k
    calc (∫ x, ‖F k x‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
        ≤ ∫ _x, |c k| ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x => norm_nonneg _)
            (integrable_const _)
          exact Filter.Eventually.of_forall fun x => hF_bound k x
      _ = |c k| * (volume.restrict (Set.Ioc (0 : ℝ) 1) Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def]
          ring
      _ = |c k| := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]
          norm_num
  have hswap :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hIoc : (∫ x in (0 : ℝ)..1,
        Real.cos ((n : ℝ) * Real.pi * x) * (∑' k, c k * cosineMode k x))
      = ∑' k, ∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h1 : (∫ x in Set.Ioc (0:ℝ) 1,
          Real.cos ((n : ℝ) * Real.pi * x) *
            (∑' k, c k * cosineMode k x) ∂volume)
        = ∫ x, (∑' k, F k x) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => hpt x)
    rw [h1, ← hswap]
  rw [hIoc]
  have hterm : ∀ k, (∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
      = c k *
        ∫ x in (0 : ℝ)..1,
          Chemotaxis.CosineSpectrum.cosineMode n x *
            Chemotaxis.CosineSpectrum.cosineMode k x := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _hx
    simp only [hF, Chemotaxis.CosineSpectrum.cosineMode]
    ring
  have hsingle : (∑' k, ∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
      = ∫ x, F n x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    apply tsum_eq_single
    intro k hk
    rw [hterm k, Chemotaxis.CosineSpectrum.cosineMode_orthogonal (Ne.symm hk),
      mul_zero]
  rw [hsingle, hterm n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Chemotaxis.CosineSpectrum.cosineMode_self_integral_zero]
    norm_num
  · have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    rw [Chemotaxis.CosineSpectrum.cosineMode_self_integral_of_ne_zero hne,
      if_neg hne]
    ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- `unitIntervalCosineHeatValue t a x = ∑'ₖ (e^{−tλₖ} aₖ)·cosineMode k x`:
the heat value is literally the cosine series with damped coefficients. -/
theorem heatValue_eq_cosineSeries (t : ℝ) (a : ℕ → ℝ) (x : ℝ) :
    unitIntervalCosineHeatValue t a x
      = ∑' k, (Real.exp (-t * (λ_ k)) * a k) * cosineMode k x := by
  unfold unitIntervalCosineHeatValue unitIntervalCosineHeatPointWeight
    unitIntervalCosineMode
  apply tsum_congr
  intro k
  simp only [cosineMode]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The full spectral coefficient of the `(n+1)`-st iterate slice. -/
def iterateCoeff (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (n : ℕ)
    (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-t * (λ_ k)) * cosineCoeffs (intervalDomainLift u₀) k
    + duhamelSpectralCoeff
        (fun s k => cosineCoeffs (logisticLifted p (picardIter p u₀ n s)) k) t k
end Chemotaxis.IntervalPicardIterateRestart
end
end


