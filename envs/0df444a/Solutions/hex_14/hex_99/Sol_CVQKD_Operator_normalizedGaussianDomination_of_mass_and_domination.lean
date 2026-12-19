-- Prove2me | solution 1 for CVQKD.Operator.normalizedGaussianDomination_of_mass_and_domination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:19.611764+00:00
-- url     : https://prove2.me/submissions/f94a9850-6d20-49cc-8cb4-f6c2fc54a2c7

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_c9.hex_53.Thm_CVQKD_Operator_ae_norm_normalizedCoherent
import Theorems.hex_5d.hex_e5.Thm_CVQKD_Operator_aestronglyMeasurable_normalizedCoherent
import Theorems.hex_f1.hex_00.Thm_CVQKD_Operator_integrable_coherentRankOne
import Theorems.hex_a5.hex_48.Thm_CVQKD_Operator_normalizedMeasure_probability_of_mass
import Theorems.hex_47.hex_c4.Thm_CVQKD_Operator_normalizedOperator_eq_full_mixture
import Theorems.hex_10.hex_5e.Thm_CVQKD_Operator_normalizingMass_pos
import Theorems.hex_4e.hex_f2.Thm_CVQKD_Operator_trace_rankOne_integral_eq_mass
import Mathlib.Data.Finsupp.Encodable

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem integrable_coherentRankOne_normalizedMeasure (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (coherentRankOne n) (normalizedMeasure n η) := by
  unfold normalizedMeasure
  exact MeasureTheory.Integrable.smul_measure
    (ε := PhysicalSpace n →L[ℂ] PhysicalSpace n)
    (integrable_coherentRankOne n (by omega) hη1)
    (ENNReal.inv_ne_top.mpr
      (ne_of_gt (ENNReal.ofReal_pos.mpr (normalizingMass_pos n hn hη0 hη1))))

private theorem normalizedOperator_isPositive (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) : (normalizedOperator n η).IsPositive := by
  rw [normalizedOperator_eq_full_mixture n hn hη0 hη1]
  exact isPositive_rankOne_integral (integrable_coherentRankOne_normalizedMeasure n hn hη0 hη1)

private theorem normalizedOperator_trace_one_of_mass (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hmass : truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η)) :
    positiveOperatorTrace (normalizedOperator n η) = 1 := by
  let := normalizedMeasure_probability_of_mass n hn hη0 hη1 hmass
  have : IsFiniteMeasure ((ENNReal.ofReal (normalizingMass n η))⁻¹ • truncatedMeasure n η) :=
    inferInstanceAs (IsFiniteMeasure (normalizedMeasure n η))
  let : Countable (Occupation (PhysicalModes n)) :=
    inferInstanceAs (Countable (PhysicalModes n →₀ ℕ))
  rw [normalizedOperator_eq_full_mixture n hn hη0 hη1]
  have hm := (aestronglyMeasurable_normalizedCoherent n (by omega) hη1).smul_measure
    ((ENNReal.ofReal (normalizingMass n η))⁻¹)
  have hnorm := Measure.ae_smul_measure (ae_norm_normalizedCoherent n (by omega) hη1)
    ((ENNReal.ofReal (normalizingMass n η))⁻¹)
  exact (trace_rankOne_integral_eq_mass (occupationBasis (ι := Occupation (PhysicalModes n)))
    hm hnorm).trans (measure_univ (μ := normalizedMeasure n η))

private theorem real_smul_le_real_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S T : H →L[ℂ] H} (h : S ≤ T) {a : ℝ} (ha : 0 ≤ a) :
    a • S ≤ a • T := by
  rw [ContinuousLinearMap.le_def, ← smul_sub, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  apply ((ContinuousLinearMap.le_def S T).mp h).smul_of_nonneg
  change (0 : ℂ) ≤ (a : ℂ)
  exact_mod_cast ha

private theorem normalizedOperator_domination_of_unnormalized (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (hdom : (1 - errorBound n K η) • pairCutoffProjection n K ≤ truncatedOperator n η) :
    pairCutoffProjection n K ≤
      (normalizingMass n η / (1 - errorBound n K η)) • normalizedOperator n η := by
  have ha : 0 < 1 - errorBound n K η := sub_pos.mpr herr
  have hm : normalizingMass n η ≠ 0 := (normalizingMass_pos n hn hη0 hη1).ne'
  have h := real_smul_le_real_smul hdom (inv_nonneg.mpr ha.le)
  rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
  convert h using 1
  rw [normalizedOperator, smul_smul]
  congr 1
  field_simp

/-- A trace-one positive reference cannot dominate this actual finite-rank
projection with a coefficient smaller than its actual rank. -/
private theorem pairCutoff_finrank_le_coefficient (n K : ℕ)
    (τ : PhysicalSpace n →L[ℂ] PhysicalSpace n) (hτ : τ.IsPositive)
    (htrace : positiveOperatorTrace τ = 1) (c : ℝ) (hc : 0 ≤ c)
    (hdom : pairCutoffProjection n K ≤ c • τ) :
    (Module.finrank ℂ (pairCutoff n K) : ℝ) ≤ c := by
  classical
  let V := pairCutoff n K
  let b := stdOrthonormalBasis ℂ V
  let v : Fin (Module.finrank ℂ V) → PhysicalSpace n := fun i => b i
  have hv : Orthonormal ℂ v := V.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  have hsum : (∑ i, (inner ℂ (v i) (τ (v i))).re) ≤ 1 := by
    have h := finite_orthonormal_diagonal_le_trace τ v hv
    have hnonneg (i : Fin (Module.finrank ℂ V)) (_ : i ∈ Finset.univ) :
        0 ≤ (inner ℂ (v i) (τ (v i))).re := hτ.re_inner_nonneg_right (v i)
    rw [htrace, ← ENNReal.ofReal_sum_of_nonneg
      hnonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using h)
  have hdiag (i : Fin (Module.finrank ℂ V)) :
      1 ≤ c * (inner ℂ (v i) (τ (v i))).re := by
    have h := ((ContinuousLinearMap.le_def _ _).mp hdom).re_inner_nonneg_right (v i)
    have hp : pairCutoffProjection n K (v i) = v i := V.starProjection_eq_self_iff.mpr (b i).property
    change 0 ≤ (inner ℂ (v i) (c • τ (v i) - pairCutoffProjection n K (v i))).re at h
    rw [hp, inner_sub_right, Complex.sub_re,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right,
      RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
    change 0 ≤ ((c : ℂ) * inner ℂ (v i) (τ (v i))).re - (inner ℂ (v i) (v i)).re at h
    have hself : (inner ℂ (v i) (v i)).re = 1 := by
      calc
        _ = ‖v i‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm
        _ = 1 := by rw [hv.norm_eq_one i, one_pow]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hself] at h
    exact sub_nonneg.mp h
  calc
    (Module.finrank ℂ V : ℝ) = ∑ _i : Fin (Module.finrank ℂ V), (1 : ℝ) := by simp
    _ ≤ ∑ i, c * (inner ℂ (v i) (τ (v i))).re := Finset.sum_le_sum (fun i _ => hdiag i)
    _ = c * ∑ i, (inner ℂ (v i) (τ (v i))).re := (Finset.mul_sum _ _ _).symm
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hsum hc
    _ = c := mul_one _
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 4 ≤ n)
    (K : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (hmass : truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η))
    (hdom : (1 - errorBound n K η) • pairCutoffProjection n K ≤ truncatedOperator n η) :
    IsProbabilityMeasure (normalizedMeasure n η) ∧
    Integrable (coherentRankOne n) (normalizedMeasure n η) ∧
    normalizedOperator n η = ∫ A, coherentRankOne n A ∂normalizedMeasure n η ∧
    0 ≤ normalizedOperator n η ∧
    positiveOperatorTrace (normalizedOperator n η) = 1 ∧
    pairCutoffProjection n K ≤
      (normalizingMass n η / (1 - errorBound n K η)) • normalizedOperator n η ∧
    (Module.finrank ℂ (pairCutoff n K) : ℝ) ≤
      normalizingMass n η / (1 - errorBound n K η) := by
  have hpos := normalizedOperator_isPositive n hn hη0 hη1
  have htrace := normalizedOperator_trace_one_of_mass n hn hη0 hη1 hmass
  have hnormdom := normalizedOperator_domination_of_unnormalized n hn K hη0 hη1 herr hdom
  refine ⟨normalizedMeasure_probability_of_mass n hn hη0 hη1 hmass,
    integrable_coherentRankOne_normalizedMeasure n hn hη0 hη1,
    normalizedOperator_eq_full_mixture n hn hη0 hη1,
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hpos, htrace, hnormdom, ?_⟩
  exact pairCutoff_finrank_le_coefficient n K _ hpos htrace _
    (div_nonneg (normalizingMass_pos n hn hη0 hη1).le (sub_pos.mpr herr).le) hnormdom
