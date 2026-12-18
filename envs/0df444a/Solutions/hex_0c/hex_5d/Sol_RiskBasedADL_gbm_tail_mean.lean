-- Prove2me | solution 1 for RiskBasedADL.gbm_tail_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:27:57.355486+00:00
-- url     : https://prove2.me/submissions/a1af7438-075b-4ccf-b420-7108306faa53

import Mathlib
import Definitions.hex_52.hex_e0.Def_RiskBasedADL_GBM

open MeasureTheory ProbabilityTheory Set Real

namespace RBADL_CVAR_GBM

theorem tilt (b c : ℝ) :
    ∫ z, (Ici c).indicator (fun z => rexp (b * z)) z ∂(gaussianReal 0 1) =
      rexp (b ^ 2 / 2) * cdf (gaussianReal 0 1) (b - c) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : (fun z => gaussianPDFReal 0 1 z • (Ici c).indicator (fun z => rexp (b * z)) z) =
      fun z => rexp (b ^ 2 / 2) * (Ici c).indicator (gaussianPDFReal b 1) z := by
    funext z
    by_cases hz : z ∈ Ici c
    · rw [indicator_of_mem hz, indicator_of_mem hz, gaussianPDFReal_def, gaussianPDFReal_def,
        smul_eq_mul]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
  rw [hpt, integral_const_mul, integral_indicator measurableSet_Ici]
  congr 1
  have h1 : (gaussianReal b 1).real (Ici c) = ∫ x in Ici c, gaussianPDFReal b 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ici
        (fun x _ => gaussianPDFReal_nonneg _ _ x))]
  rw [← h1, cdf_eq_real]
  have h2 : gaussianReal b 1 = (gaussianReal 0 1).map (b - ·) := by
    rw [gaussianReal_map_const_sub, sub_zero]
  rw [h2, Measure.real, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith

/-- transfer of an integral of a function of `Z` to the standard normal law -/
theorem integral_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : Measurable Z) (hlaw : P.map Z = gaussianReal 0 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (Z ω) ∂P = ∫ z, f z ∂(gaussianReal 0 1) := by
  rw [← hlaw, integral_map hZ.aemeasurable hf.aestronglyMeasurable]

end RBADL_CVAR_GBM

open RiskBasedADL RBADL_CVAR_GBM in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (pT Z : Ω → ℝ) (pτ mu σ Δ β : ℝ) (hpτ : 0 < pτ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hβ : β ∈ Set.Ioo 0 1) (hgbm : IsGBM P pT Z pτ mu σ Δ) :
    tailMean P pT (gbmPBeta pτ mu σ Δ β) β =
      pτ * Real.exp (mu * Δ) * stdNormalCdf (σ * Real.sqrt Δ - stdNormalQuantile β) / (1 - β) := by
  obtain ⟨hZ, hlaw, hp⟩ := hgbm
  set a := (mu - σ ^ 2 / 2) * Δ
  set b := σ * Real.sqrt Δ
  set zβ := stdNormalQuantile β
  have hb : 0 < b := mul_pos hσ (Real.sqrt_pos.2 hΔ)
  unfold tailMean
  congr 1
  have hfun : (fun ω => Set.indicator {ω | gbmPBeta pτ mu σ Δ β ≤ pT ω} pT ω) =
      fun ω => (pτ * rexp a) * (Ici zβ).indicator (fun z => rexp (b * z)) (Z ω) := by
    funext ω
    have hiff : gbmPBeta pτ mu σ Δ β ≤ pT ω ↔ Z ω ∈ Ici zβ := by
      rw [hp ω, gbmPBeta, mem_Ici, mul_le_mul_iff_of_pos_left hpτ, Real.exp_le_exp,
        add_le_add_iff_left, mul_le_mul_iff_of_pos_left hb]
    by_cases h : Z ω ∈ Ici zβ
    · rw [indicator_of_mem (show ω ∈ {ω | gbmPBeta pτ mu σ Δ β ≤ pT ω} from hiff.2 h),
        indicator_of_mem h, hp ω, Real.exp_add]; ring
    · rw [indicator_of_notMem (show ω ∉ {ω | gbmPBeta pτ mu σ Δ β ≤ pT ω} from
        fun h' => h (hiff.1 h')), indicator_of_notMem h, mul_zero]
  rw [hfun, integral_const_mul,
    integral_comp hZ hlaw ((Measurable.indicator (by fun_prop) measurableSet_Ici)), tilt]
  unfold stdNormalCdf
  have hb2 : b ^ 2 = σ ^ 2 * Δ := by
    simp only [b]; rw [mul_pow, Real.sq_sqrt hΔ.le]
  have he : rexp a * rexp (b ^ 2 / 2) = rexp (mu * Δ) := by
    rw [← Real.exp_add, hb2]; congr 1; simp only [a]; ring
  rw [← he]; ring
