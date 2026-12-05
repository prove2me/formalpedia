-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_3_ii_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:41:57.883756+00:00
-- url     : https://prove2.me/submissions/a07c9cc3-25d1-4b67-9f30-de8810c8e31e

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_9d.hex_8e.Thm_Kyprianou_Ch08_StageB_sourceBVStrictlySubcriticalTailV1
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1
import Theorems.hex_0f.hex_5c.Thm_Kyprianou_Ch08_StageB_descendingRenewalMeasureFiniteLaplaceV1
import Theorems.hex_5d.hex_9e.Thm_Kyprianou_Ch08_StageB_descendingRenewalSeriesBothTransformsV1
import Theorems.hex_a8.hex_c7.Thm_Kyprianou_Ch08_StageB_finiteMeasureScaleCdfIdentificationV1
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem real_of_ennreal_laplace {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (c : ℝ) (hc : 0 ≤ c) (hL : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal c) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = c := by
  have hI : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_of_nonneg (h0 _)]
    rw [hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  have h := integral_eq_lintegral_of_nonneg_ae (μ := μ) (Filter.Eventually.of_forall h0) hf.aestronglyMeasurable
  rw [hL, ENNReal.toReal_ofReal hc] at h
  exact h

theorem solution : exercise8_3_ii_v3 := by
  intro Ω _ P _ D ψ W hψ hBV hup hW
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  let K := descendingJumpTail D.triplet.levyMeasure
  let ν := descendingRenewalMeasure D.triplet.levyMeasure d
  let J := fun s : ℝ => ∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * K y
  obtain ⟨hK, hd, hgap⟩ := sourceBVStrictlySubcriticalTailV1 Ω P D hBV hup
  change 0 < d at hd
  change d⁻¹ * (∫ y in Ioi (0 : ℝ), K y) < 1 at hgap
  change IntegrableOn K (Ioi 0) volume at hK
  obtain ⟨hs, ha, hν, hνLap⟩ := descendingRenewalMeasureFiniteLaplaceV1 _ d hd hK hgap
  obtain ⟨β, hfin, hsupp, hac, hsum, hL⟩ := descendingRenewalSeriesBothTransformsV1 ν hs ha hν
  let c := ENNReal.ofReal d⁻¹
  let m := c • β
  have hcm (A : Set ℝ) : m A = c * β A := Measure.smul_apply c β A
  haveI : IsFiniteMeasure m := ⟨by
    rw [hcm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top⟩
  have hm0 : m (Iio 0) = 0 := by rw [hcm, hsupp, mul_zero]
  have hmac : m.restrict (Ioi 0) ≪ (volume : Measure ℝ) := by
    intro A hA
    rw [Measure.restrict_smul, Measure.smul_apply, hac hA, smul_zero]
  have hJ0 (s : ℝ) : 0 ≤ J s :=
    integral_nonneg fun y => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
  have hJgap (s : ℝ) (hp : 0 < s) : J s < d := by
    have hJI : IntegrableOn (fun y => Real.exp (-s*y) * K y) (Ioi 0) volume := by
      simpa only [K, neg_mul] using (sourceBVNormalizedTailV1 Ω P D hBV s hp).1
    have hle : J s ≤ ∫ y in Ioi (0 : ℝ), K y := by
      apply integral_mono_ae hJI hK
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le)
          (show 0 < y from hy).le))
    apply lt_of_le_of_lt hle
    rw [← div_eq_inv_mul] at hgap
    simpa only [one_mul] using (div_lt_iff₀ hd).1 hgap
  have hψT (s : ℝ) (hp : 0 < s) : ψ s = s * (d - J s) := by
    have h := (sourceBVNormalizedTailV1 Ω P D hBV s hp).2
    have hT : ψ s = tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure s := by
      rw [(hψ s 1 hp.le zero_lt_one).2]
      change Real.log (∫ w, Real.exp (s * D.X 1 w) ∂P) / ((1 : NNReal) : ℝ) = _
      rw [(source_result81_law_positive_mgf Ω P D 1 s hp.le).2]
      simp
    rw [← hT] at h
    have h' : ψ s / s = d - J s := by simpa only [d, J, K, neg_mul] using h
    exact ((div_eq_iff hp.ne').1 h').trans (mul_comm _ _)
  have hΨpos (s : ℝ) (hp : 0 < s) : 0 < ψ s := by
    rw [hψT s hp]
    exact mul_pos hp (sub_pos.mpr (hJgap s hp))
  have hWz := hW 0 le_rfl
  have hΦ0 : Phi ψ 0 = 0 := by
    have h := hWz.1.2.1
    change 0 ≤ Phi ψ 0 ∧ ψ (Phi ψ 0) = 0 at h
    by_contra hh
    exact (hΨpos _ (lt_of_le_of_ne h.1 (Ne.symm hh))).ne' h.2
  have hnorm (s : ℝ) (hp : 0 < s) :
      c * (1 - ENNReal.ofReal (d⁻¹ * J s))⁻¹ = ENNReal.ofReal ((d - J s)⁻¹) := by
    have hratio : 0 < 1 - d⁻¹ * J s := by
      rw [← div_eq_inv_mul]
      linarith [(div_lt_iff₀ hd).2 (by simpa using hJgap s hp : J s < 1*d)]
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (mul_nonneg (inv_nonneg.mpr hd.le) (hJ0 s)),
      ← ENNReal.ofReal_inv_of_pos hratio]
    change ENNReal.ofReal d⁻¹ * ENNReal.ofReal ((1 - d⁻¹ * J s)⁻¹) = _
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    congr 1
    have he : 1 - d⁻¹ * J s = (d - J s) / d := by
      field_simp [hd.ne']
    rw [he, inv_div, div_eq_mul_inv]
    calc
      d⁻¹ * (d * (d - J s)⁻¹) = (d⁻¹ * d) * (d - J s)⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ hd.ne', one_mul]
  have hpack (s : ℝ) (hp : 0 < s) :
      (∫ x in Ici (0 : ℝ), Real.exp (-s * x) ∂m) = (d - J s)⁻¹ ∧
      IntegrableOn (fun x => Real.exp (-s*x) * (m (Iic x)).toReal) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * (m (Iic x)).toReal) = (ψ s)⁻¹ := by
    have hLν : (∫⁻ x, ENNReal.ofReal (Real.exp (-s*x)) ∂ν) = ENNReal.ofReal (d⁻¹ * J s) :=
      hνLap s hp
    have h := hL s hp
    dsimp only at h
    rw [hLν] at h
    have hmres : m.restrict (Ici 0) = m := by
      apply Measure.restrict_eq_self_of_ae_mem
      rw [ae_iff]
      rw [show {a : ℝ | a ∉ Ici 0} = Iio 0 by
        ext a
        change (¬ 0 ≤ a) ↔ a < 0
        exact not_le]
      exact hm0
    have hmL : (∫⁻ x, ENNReal.ofReal (Real.exp (-s*x)) ∂(m.restrict (Ici 0))) =
        ENNReal.ofReal ((d - J s)⁻¹) := by
      rw [hmres]
      change (∫⁻ x, ENNReal.ofReal (Real.exp (-s*x)) ∂(c • β)) = _
      rw [lintegral_smul_measure, smul_eq_mul, h.1, hnorm s hp]
    have hmR := (real_of_ennreal_laplace (μ := m.restrict (Ici 0)) (by fun_prop)
      (fun x => Real.exp_nonneg (-s*x)) _ (inv_nonneg.mpr (sub_nonneg.mpr (hJgap s hp).le)) hmL).2
    refine ⟨hmR, ?_⟩
    have hmCDF : Measurable (fun x : ℝ => (m (Iic x)).toReal) :=
      (Monotone.measurable fun x y hxy => measure_mono (Iic_subset_Iic.mpr hxy)).ennreal_toReal
    have hlapCdf : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s*x) * (m (Iic x)).toReal)) =
        ENNReal.ofReal ((ψ s)⁻¹) := by
      let B := fun x : ℝ => ENNReal.ofReal (Real.exp (-s*x)) * β (Iic x)
      have hB : Measurable B :=
        (Measurable.ennreal_ofReal (by fun_prop)).mul
          (Monotone.measurable fun x y hxy => measure_mono (Iic_subset_Iic.mpr hxy))
      have hpoint (x : ℝ) :
          ENNReal.ofReal (Real.exp (-s*x) * (m (Iic x)).toReal) = c * B x := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _), hcm]
        exact mul_left_comm _ _ _
      simp_rw [hpoint]
      rw [lintegral_const_mul _ hB, h.2, mul_left_comm c, hnorm s hp,
        ← ENNReal.ofReal_mul (div_nonneg zero_le_one hp.le), hψT s hp]
      congr 1
      field_simp [hp.ne', (sub_pos.mpr (hJgap s hp)).ne']
    exact real_of_ennreal_laplace ((by fun_prop : Measurable (fun x : ℝ => Real.exp (-s*x))).mul hmCDF)
      (fun x => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
      _ (inv_nonneg.mpr (hΨpos _ hp).le) hlapCdf
  refine ⟨m, ?_, ?_, ?_⟩
  · apply finiteMeasureScaleCdfIdentificationV1 m hm0 hmac _ hWz.2.2.2.1 (fun x _ => hWz.2.2.1 x)
    intro s hp
    have hScale := hWz.2.2.2.2.2 s hp.le (by rwa [hΦ0])
    have hM := (hpack s hp).2
    refine ⟨hScale.1, ?_, hM.1⟩
    rw [hScale.2, hM.2, sub_zero]
  · exact fun s hp => (hpack s hp).1
  · intro A hA
    rw [hcm, hsum A hA]
