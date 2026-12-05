-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceExercise84ForwardV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:07:28.702927+00:00
-- url     : https://prove2.me/submissions/c6ca06ea-53a8-4545-8f40-147fb5427138

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_9d.hex_8e.Thm_Kyprianou_Ch08_StageB_sourceBVStrictlySubcriticalTailV1
import Theorems.hex_1c.hex_2c.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_ii_v3
import Theorems.hex_18.hex_a4.Thm_Kyprianou_Ch08_StageB_negativeTailContinuousIffAtomlessV1
import Theorems.hex_ee.hex_60.Thm_Kyprianou_Ch08_StageB_contDiffOneOfContinuousSubcriticalRenewalV1
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hup : DriftsToPositiveInfinity P D.X)
    (hatom : HasAtomlessNegativeLevyMeasure D.triplet.levyMeasure) :
    ContDiffOn ℝ 1 (W 0) (Ioi (0 : ℝ)) := by
  let j := D.triplet.levyMeasure
  let d := bvDrift (-D.triplet.drift) j
  let K := descendingJumpTail j
  let ν := descendingRenewalMeasure j d
  let κ := (Ioi (0 : ℝ)).indicator (fun x : ℝ => d⁻¹ * K x)
  let M := measureConvolvePow ν
  let ρ : ℝ := d⁻¹ * (∫ x in Ioi (0 : ℝ), K x)
  obtain ⟨hKI, hd, hρlt⟩ := sourceBVStrictlySubcriticalTailV1 Ω P D hBV hup
  change IntegrableOn K (Ioi 0) volume at hKI
  change 0 < d at hd
  change ρ < 1 at hρlt
  have hd0 : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hKpos (x : ℝ) : 0 ≤ K x := ENNReal.toReal_nonneg
  have hfin (a : ℝ) (ha : a < 0) : j (Iic a) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (D.triplet.levyMeasure_isLevyMeasure.measure_setOf_abs_ge_lt_top (neg_pos.mpr ha)).ne ?_
    apply measure_mono
    intro x hx
    have hxa : x ≤ a := hx
    change -a ≤ |x|
    rw [abs_of_neg (hxa.trans_lt ha)]
    exact neg_le_neg hxa
  have hKcont : ContinuousOn K (Ioi 0) :=
    (negativeTailContinuousIffAtomlessV1 j D.negativeJumps hfin).2 hatom
  have hκeq (x : ℝ) (hx : x ∈ Ioi 0) : κ x = d⁻¹ * K x :=
    indicator_of_mem hx _
  have hκzero (x : ℝ) (hx : x ≤ 0) : κ x = 0 :=
    indicator_of_notMem (show x ∉ Ioi 0 from not_lt.mpr hx) _
  have hκpos (x : ℝ) : 0 ≤ κ x := by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [hκeq x hx]
      exact mul_nonneg hd0 (hKpos x)
    · rw [hκzero x (le_of_not_gt hx)]
  have hmK : Measurable K := by
    apply Measurable.ennreal_toReal
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (Iio_subset_Iio (neg_le_neg hab))
  have hκm : Measurable κ := (measurable_const.mul hmK).indicator measurableSet_Ioi
  have hκI : IntegrableOn κ (Ioi 0) volume :=
    IntegrableOn.congr_fun (hKI.const_mul d⁻¹) (fun x hx => (hκeq x hx).symm) measurableSet_Ioi
  have hκmass : (∫ x in Ioi (0 : ℝ), κ x) = ρ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hκeq, integral_const_mul]
  have hκanti : AntitoneOn κ (Ioi 0) := by
    intro a ha b hb hab
    rw [hκeq a ha, hκeq b hb]
    apply mul_le_mul_of_nonneg_left _ hd0
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top (hfin (-a) (neg_neg_of_pos ha)) (measure_mono Iio_subset_Iic_self))
      (measure_mono (Iio_subset_Iio (neg_le_neg hab)))
  have hνeq : ν = volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x)) := by
    change descendingRenewalMeasure j d = _
    unfold descendingRenewalMeasure
    rw [← withDensity_indicator measurableSet_Ioi]
    congr 1
    funext x
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx, hκeq x hx]
    · rw [indicator_of_notMem hx, hκzero x (le_of_not_gt hx), ENNReal.ofReal_zero]
  have hνMass : ν univ = ENNReal.ofReal ρ := by
    change ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (d⁻¹ * K x))) univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hKI.const_mul d⁻¹)
        (Eventually.of_forall (fun x => mul_nonneg hd0 (hKpos x))),
      integral_const_mul]
  obtain ⟨m, hm, _hlap, hsum⟩ := part_exercise8_3_ii_v3 Ω P D ψ W hψ hBV hup hW
  have hWdiff (x : ℝ) (hx : 0 < x) :
      W 0 x - W 0 0 = d⁻¹ * ((Measure.sum M) (Ioc (0 : ℝ) x)).toReal := by
    have hn : 0 ≤ W 0 x - W 0 0 := by
      apply sub_nonneg.mpr
      exact (hW 0 le_rfl).2.2.2.2.1 (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr hx.le) hx.le
    have heq := hm.2.2 0 x le_rfl hx.le
    rw [hsum _ measurableSet_Ioc, ← Measure.sum_apply M measurableSet_Ioc] at heq
    have heq' := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd0, ENNReal.toReal_ofReal hn] at heq'
    exact heq'.symm
  have hρ0 : 0 ≤ ρ := mul_nonneg hd0 (integral_nonneg hKpos)
  rcases eq_or_lt_of_le hρ0 with hz | hp
  · have hv0 : ν = 0 := Measure.measure_univ_eq_zero.1 (by rw [hνMass, ← hz, ENNReal.ofReal_zero])
    have hvpow (n : ℕ) : M (n + 1) = 0 := by
      change measureConvolve ν (M n) = 0
      rw [hv0]
      simp [measureConvolve]
    refine (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => W 0 0) (Ioi 0)).congr ?_
    intro x hx
    have hM : (Measure.sum M) (Ioc (0 : ℝ) x) = 0 := by
      rw [Measure.sum_apply _ measurableSet_Ioc]
      apply ENNReal.tsum_eq_zero.mpr
      intro n
      cases n with
      | zero => simp [M, measureConvolvePow, Measure.dirac_apply' _ measurableSet_Ioc]
      | succ n =>
        change M (n + 1) (Ioc 0 x) = 0
        simp [hvpow n]
    have h := hWdiff x hx
    rw [hM, ENNReal.toReal_zero, mul_zero, sub_eq_zero] at h
    exact h
  · have hκcont : ContinuousOn κ (Ioi 0) :=
      (continuousOn_const.mul hKcont).congr hκeq
    apply contDiffOneOfContinuousSubcriticalRenewalV1 κ (W 0) ρ d⁻¹ hp hρlt
      hκcont hκm hκanti hκzero hκpos hκI hκmass M rfl ?_ hWdiff
    intro n
    rw [← hνeq]
    rfl


