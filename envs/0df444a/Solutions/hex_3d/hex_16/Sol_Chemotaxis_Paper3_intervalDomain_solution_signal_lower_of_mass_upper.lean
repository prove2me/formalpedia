-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_solution_signal_lower_of_mass_upper
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:33:42.222004+00:00
-- url     : https://prove2.me/submissions/bcd7c497-5da4-4081-a0cc-0c8133b06631

import Definitions.hex_10.hex_ef.Def_Chemotaxis_Paper2_IntervalChiNegPointwiseResolverBounds
import Definitions.hex_17.hex_11.Def_Chemotaxis_Paper2_IntervalDomainLogisticWeakH2Conversion
import Definitions.hex_81.hex_bb.Def_Chemotaxis_Paper2_IntervalTruncatedWeakBarrierComparison
import Definitions.hex_65.hex_2e.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
import Mathlib
import Theorems.hex_84.hex_58.Thm_Chemotaxis_Paper3_cosineResolver_ge_massGap_interior

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalSemigroupComposition
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalTruncatedWeakBarrierComparison
open Chemotaxis.PDE (intervalNeumannResolverWeight)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The resolved cosine series is continuous in space.  The summable majorant
is exactly the existing `ℓ²` source / `ℓ²` resolvent-weight estimate. -/
theorem cosineResolver_continuous (p : CM2Params) {f : ℝ → ℝ}
    (hfsq : Summable (fun k : ℕ => (cosineCoeffs f k) ^ 2)) :
    Continuous (fun x => ∑' k, cosineCoeffs f k * unitIntervalCosineMode k x /
      (p.μ + unitIntervalCosineEigenvalue k)) := by
  have hmajor := summable_abs_sourceCoeff_mul_weight (p := p) hfsq
  refine continuous_tsum (fun k => ?_) hmajor (fun k x => ?_)
  · unfold unitIntervalCosineMode
    fun_prop
  · have hdpos : 0 < p.μ + unitIntervalCosineEigenvalue k := by
      have hlam : 0 ≤ unitIntervalCosineEigenvalue k := by
        unfold unitIntervalCosineEigenvalue
        positivity
      linarith [p.hμ]
    have heig : intervalNeumannResolverWeight p k =
        1 / (p.μ + unitIntervalCosineEigenvalue k) := by
      rw [intervalNeumannResolverWeight]
      congr 2
      rw [show unitIntervalNeumannSpectrum.eigenvalue k =
        (k : ℝ) ^ 2 * Real.pi ^ 2 from rfl, unitIntervalCosineEigenvalue]
      ring
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hdpos, heig,
      div_eq_mul_inv, one_div]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hdpos.le)
    calc
      |cosineCoeffs f k| * |unitIntervalCosineMode k x|
          ≤ |cosineCoeffs f k| * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [unitIntervalCosineMode]
            exact Real.abs_cos_le_one _
      _ = |cosineCoeffs f k| := mul_one _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Closed-interval quantitative mass-to-resolver bound.  Endpoint values are
obtained from the interior theorem by continuity; no boundary maximum
principle or compactness package is assumed. -/
theorem cosineResolver_ge_massGap_Icc
    (p : CM2Params) {f : ℝ → ℝ} {B : ℝ}
    (hf_cont : Continuous f) (hB : 0 ≤ B)
    (hf_nonneg : ∀ y, 0 ≤ f y) (hf_bound : ∀ y, |f y| ≤ B)
    (hf_int : Integrable f (intervalMeasure 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    unitIntervalResolverMassGapConstant p * (∫ y, f y ∂(intervalMeasure 1)) ≤
      ∑' k, cosineCoeffs f k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := by
  let Rf : ℝ → ℝ := fun z => ∑' k,
    cosineCoeffs f k * unitIntervalCosineMode k z /
      (p.μ + unitIntervalCosineEigenvalue k)
  have hfsq : Summable (fun n : ℕ => (cosineCoeffs f n) ^ 2) :=
    cosineCoeffs_sq_summable_of_continuousOn hf_cont.continuousOn
  have hRf_cont : Continuous Rf := by
    simpa [Rf] using cosineResolver_continuous p hfsq
  have hsub : Ioo (0 : ℝ) 1 ⊆
      {z : ℝ | unitIntervalResolverMassGapConstant p *
        (∫ y, f y ∂(intervalMeasure 1)) ≤ Rf z} := by
    intro z hz
    simpa [Rf] using cosineResolver_ge_massGap_interior p hf_cont hB hf_nonneg
      hf_bound hf_int hz
  have hclosed : Icc (0 : ℝ) 1 ⊆
      {z : ℝ | unitIntervalResolverMassGapConstant p *
        (∫ y, f y ∂(intervalMeasure 1)) ≤ Rf z} := by
    rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact (isClosed_le continuous_const hRf_cont).closure_subset_iff.mpr hsub
  exact hclosed hx
end Chemotaxis.Paper3
end
end

section
open Chemotaxis.Paper2
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A globally continuous nonnegative profile bounded by `M` is integrable
against the unit-interval measure. -/
theorem intervalMeasure_integrable_of_continuous_nonneg_le
    {U : ℝ → ℝ} {M : ℝ}
    (hU_cont : Continuous U) (hU_nonneg : ∀ y, 0 ≤ U y)
    (hU_le : ∀ y, U y ≤ M) :
    Integrable U (intervalMeasure 1) := by
  apply intervalMeasure_integrable_of_abs_bound hU_cont.aestronglyMeasurable
  · intro y
    rw [abs_of_nonneg (hU_nonneg y)]
    exact hU_le y
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The power of a bounded nonnegative continuous profile is integrable. -/
theorem intervalMeasure_rpow_integrable_of_continuous_nonneg_le
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    {U : ℝ → ℝ} {M : ℝ}
    (hU_cont : Continuous U) (hU_nonneg : ∀ y, 0 ≤ U y)
    (hU_le : ∀ y, U y ≤ M) :
    Integrable (fun y => U y ^ gamma) (intervalMeasure 1) := by
  have hM : 0 ≤ M := le_trans (hU_nonneg 0) (hU_le 0)
  apply intervalMeasure_integrable_of_abs_bound (M := M ^ gamma)
    ((Real.continuous_rpow_const hgamma).comp hU_cont).aestronglyMeasurable
  intro y
  change |U y ^ gamma| ≤ M ^ gamma
  rw [abs_of_nonneg (Real.rpow_nonneg (hU_nonneg y) _)]
  exact Real.rpow_le_rpow (hU_nonneg y) (hU_le y) hgamma
end Chemotaxis.Paper3
end
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.PDE
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomainLogisticWeakH2Conversion
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalMeasure_one_isProbability_signalFloor :
    IsProbabilityMeasure (intervalMeasure 1) := by
  constructor
  unfold intervalMeasure intervalSet
  simp [Real.volume_Icc]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A nonnegative profile of mass `uStar` and height at most `M` has the
uniform power-mass lower bound used in Lemma 3.5. -/
theorem intervalMinimalPowerMassLower_le_integral
    (p : CM2Params) {U : ℝ → ℝ} {uStar M : ℝ}
    (hU_cont : Continuous U) (hU_nonneg : ∀ y, 0 ≤ U y)
    (hU_le : ∀ y, U y ≤ M)
    (hmass : (∫ y, U y ∂(intervalMeasure 1)) = uStar) :
    intervalMinimalPowerMassLower p uStar M ≤
      ∫ y, U y ^ p.γ ∂(intervalMeasure 1) := by
  let : IsProbabilityMeasure (intervalMeasure 1) :=
    intervalMeasure_one_isProbability_signalFloor
  have hUint : Integrable U (intervalMeasure 1) :=
    intervalMeasure_integrable_of_continuous_nonneg_le
      hU_cont hU_nonneg hU_le
  have hUpowInt : Integrable (fun y => U y ^ p.γ) (intervalMeasure 1) :=
    intervalMeasure_rpow_integrable_of_continuous_nonneg_le
      p.γ p.hγ.le hU_cont hU_nonneg hU_le
  by_cases hγ1 : p.γ ≤ 1
  · have hexp : p.γ - 1 ≤ 0 := sub_nonpos.mpr hγ1
    have hpoint : ∀ y, M ^ (p.γ - 1) * U y ≤ U y ^ p.γ := by
      intro y
      by_cases hUy : U y = 0
      · simp only [hUy, mul_zero]
        exact Real.rpow_nonneg (show (0 : ℝ) ≤ 0 by norm_num) _
      · have hUpos : 0 < U y := lt_of_le_of_ne (hU_nonneg y) (Ne.symm hUy)
        have hpow : M ^ (p.γ - 1) ≤ U y ^ (p.γ - 1) :=
          Real.rpow_le_rpow_of_nonpos hUpos (hU_le y) hexp
        have hadd := Real.rpow_add hUpos (p.γ - 1) 1
        rw [Real.rpow_one] at hadd
        calc
          M ^ (p.γ - 1) * U y ≤ U y ^ (p.γ - 1) * U y :=
            mul_le_mul_of_nonneg_right hpow hUpos.le
          _ = U y ^ ((p.γ - 1) + 1) := hadd.symm
          _ = U y ^ p.γ := by ring_nf
    have hlinearInt : Integrable
        (fun y => M ^ (p.γ - 1) * U y) (intervalMeasure 1) :=
      hUint.const_mul _
    have hmono := integral_mono hlinearInt hUpowInt hpoint
    rw [integral_const_mul, hmass] at hmono
    simpa [intervalMinimalPowerMassLower, hγ1, mul_comm] using hmono
  · have hγge : 1 ≤ p.γ := le_of_not_ge hγ1
    have hj := (convexOn_rpow hγge).map_integral_le
      (Real.continuous_rpow_const p.hγ.le).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall hU_nonneg) hUint
      (by (exact hUpowInt))
    simpa [intervalMinimalPowerMassLower, hγ1, Function.comp_apply, hmass]
      using hj
end
end Chemotaxis.Paper3
end

open Filter MeasureTheory Set Topology
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.PDE
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalDomainLogisticWeakH2Conversion
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {T t uStar M : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hM : 0 < M)
    (hmass : intervalDomain.integral (u t) = uStar)
    (hupper : ∀ z : intervalDomainPoint, u t z ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      intervalMinimalSignalLower p uStar M ≤ intervalDomainLift (v t) x := by
  let U : ℝ → ℝ := liftRepr (u t)
  have hU_cont : Continuous U := by
    apply liftRepr_continuous
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  have hU_eq : ∀ y ∈ Icc (0 : ℝ) 1,
      U y = intervalDomainLift (u t) y := by
    intro y hy
    exact liftRepr_eq_on_Icc hy
  have hU_nonneg : ∀ y, 0 ≤ U y := by
    intro y
    dsimp [U, liftRepr]
    rw [intervalDomainLift, dif_pos (clamp01_mem y)]
    exact (hsol.u_pos_prime ht.1 ht.2).le
  have hU_le : ∀ y, U y ≤ M := by
    intro y
    dsimp [U, liftRepr]
    rw [intervalDomainLift, dif_pos (clamp01_mem y)]
    exact hupper _
  have hU_mass : (∫ y, U y ∂(intervalMeasure 1)) = uStar := by
    rw [IntervalConjugateKernelIBP.intervalMeasure_one_integral_eq_intervalIntegral]
    calc
      (∫ y in (0 : ℝ)..1, U y) =
          ∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y := by
            apply intervalIntegral.integral_congr
            intro y hy
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
            exact hU_eq y hy
      _ = intervalDomain.integral (u t) := rfl
      _ = uStar := hmass
  have hmoment := intervalMinimalPowerMassLower_le_integral
    p hU_cont hU_nonneg hU_le hU_mass
  let source : ℝ → ℝ := fun y => p.ν * U y ^ p.γ
  have hsource_cont : Continuous source := by
    dsimp [source]
    exact continuous_const.mul
      ((Real.continuous_rpow_const p.hγ.le).comp hU_cont)
  have hsource_nonneg : ∀ y, 0 ≤ source y := by
    intro y
    exact mul_nonneg p.hν.le (Real.rpow_nonneg (hU_nonneg y) _)
  have hsource_upper : ∀ y, source y ≤ p.ν * M ^ p.γ := by
    intro y
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hU_nonneg y) (hU_le y) p.hγ.le) p.hν.le
  have hB : 0 ≤ p.ν * M ^ p.γ :=
    mul_nonneg p.hν.le (Real.rpow_nonneg hM.le _)
  have hsource_bound : ∀ y, |source y| ≤ p.ν * M ^ p.γ := by
    intro y
    rw [abs_of_nonneg (hsource_nonneg y)]
    exact hsource_upper y
  have hsource_int : Integrable source (intervalMeasure 1) :=
    intervalMeasure_integrable_of_abs_bound
      hsource_cont.aestronglyMeasurable hsource_bound
  have hsourceMass : p.ν * intervalMinimalPowerMassLower p uStar M ≤
      ∫ y, source y ∂(intervalMeasure 1) := by
    have hsourceIntegral : (∫ y, source y ∂(intervalMeasure 1)) =
        p.ν * ∫ y, U y ^ p.γ ∂(intervalMeasure 1) := by
      dsimp [source]
      rw [integral_const_mul]
    rw [hsourceIntegral]
    exact mul_le_mul_of_nonneg_left hmoment p.hν.le
  intro x hx
  have hresolver := cosineResolver_ge_massGap_Icc p hsource_cont hB
    hsource_nonneg hsource_bound hsource_int hx
  have hmassmul : intervalMinimalSignalLower p uStar M ≤
      unitIntervalResolverMassGapConstant p *
        (∫ y, source y ∂(intervalMeasure 1)) := by
    dsimp [intervalMinimalSignalLower]
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left hsourceMass
        (unitIntervalResolverMassGapConstant_pos p).le)
  have hsource_coeff : ∀ k,
      cosineCoeffs source k =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    calc
      cosineCoeffs source k =
          cosineCoeffs
            (fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) k := by
              apply cosineCoeffs_congr_on_Icc
              intro y hy
              dsimp [source]
              rw [hU_eq y hy]
      _ = (intervalNeumannResolverSourceCoeff p (u t) k).re := by
        symm
        exact resolverSourceCoeff_re_eq_cosineCoeffs p (u t) k
  have hsource_resolver :
      (∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k)) =
          intervalNeumannResolverR p (u t) ⟨x, hx⟩ := by
    unfold intervalNeumannResolverR
    apply tsum_congr
    intro k
    rw [hsource_coeff k, resolverCoeff_re_eq]
    have heig : unitIntervalNeumannSpectrum.eigenvalue k =
        unitIntervalCosineEigenvalue k := by
      rw [show unitIntervalNeumannSpectrum.eigenvalue k =
        (k : ℝ) ^ 2 * Real.pi ^ 2 from rfl, unitIntervalCosineEigenvalue]
      ring
    rw [heig]
    ring
  have hv :=
    IntervalChiNegH1PhysicalResolverSupBounds.solution_v_eq_resolver_pointwise_Icc
      hsol ht hx
  calc
    intervalMinimalSignalLower p uStar M ≤
        unitIntervalResolverMassGapConstant p *
          (∫ y, source y ∂(intervalMeasure 1)) := hmassmul
    _ ≤ ∑' k, cosineCoeffs source k * unitIntervalCosineMode k x /
        (p.μ + unitIntervalCosineEigenvalue k) := hresolver
    _ = intervalNeumannResolverR p (u t) ⟨x, hx⟩ := hsource_resolver
    _ = intervalDomainLift (v t) x := hv
