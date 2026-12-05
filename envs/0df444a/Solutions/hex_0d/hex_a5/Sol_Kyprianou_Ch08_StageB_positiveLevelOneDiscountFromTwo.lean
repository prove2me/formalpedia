-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveLevelOneDiscountFromTwo
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:50.46596+00:00
-- url     : https://prove2.me/submissions/af8fe8b2-dd10-4108-91fd-735c84c2aff0

import Theorems.hex_15.hex_90.Thm_Kyprianou_Ch08_StageB_noPointContactBeforeStrictNegativeCrossing
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model

open Filter MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The two-clock identity specialized to zero extra delay discount
    gives the ordinary point-hitting discount at a strictly negative level. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p x : ℝ) (hx : 0 < x)
    (hTwo : (∫ w, hitTwoTimePayoff D.X p 0 x w ∂P) =
      ∫ w, downOvershootAtNegativeLevel D.X ψ p 0 x w ∂P) :
    (∫ w, discountedAt p (hitNegative D.X x w) ∂P) =
      ∫ w, downEsscherPayoff D.X p (Phi ψ p) x w ∂P := by
  obtain ⟨F,A,hA,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hBefore := noPointContactBeforeStrictNegativeCrossing P A D hA x hx
  have hClockOrder : ∀ᵐ w ∂P, tauMinus D.X (-x) w ≤ hitNegative D.X x w := by
    filter_upwards [hA,hBefore] with w he ht
    unfold hitNegative
    apply le_sInf
    rintro _ ⟨u,hu,rfl,hu0⟩
    simpa only [tauMinus,he] using ht u hu (by simpa only [he] using hu0)
  have hLeft : (∫ w, discountedAt p (hitNegative D.X x w) ∂P) =
      ∫ w, hitTwoTimePayoff D.X p 0 x w ∂P := by
    apply integral_congr_ae
    filter_upwards [hClockOrder] with w hw
    cases hT : hitNegative D.X x w with
    | top => simp [hitTwoTimePayoff,discountedAt,hT]
    | coe t =>
      have hfin : tauMinus D.X (-x) w ≠ ⊤ := by
        rw [hT] at hw
        exact (hw.trans_lt (WithTop.coe_lt_top _)).ne
      obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
      simp [hitTwoTimePayoff,discountedAt,hT,← hr]
  have hRight : (∫ w, downOvershootAtNegativeLevel D.X ψ p 0 x w ∂P) =
      ∫ w, downEsscherPayoff D.X p (Phi ψ p) x w ∂P := by
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp only [downOvershootAtNegativeLevel,downEsscherPayoff,add_zero]
  exact hLeft.trans (hTwo.trans hRight)
