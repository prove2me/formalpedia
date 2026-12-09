-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.deterministicPathPayoffRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:57:55.288468+00:00
-- url     : https://prove2.me/submissions/ee86c852-cf99-4a44-a32f-049f868dd438

import Theorems.hex_fd.hex_49.Thm_Renaud2019_Parisian_Bridges_deterministicFutureProductPoly
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem solution {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s : ℝ≥0) (H : Ω → E) (hH : Measurable[𝓕 s] H)
    (G : E × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ w, G (H w,fun u => L.X (s+u) w - L.X s w) ∂P) =
      ∫⁻ w, ∫⁻ z, G (H w, fun u => L.X u z) ∂P ∂P := by
  let V := fun w u => L.X (s+u) w - L.X s w
  let W := fun w u => L.X u w
  letI : IsProbabilityMeasure P := L.isProbability
  have hmX (u : ℝ≥0) : Measurable (L.X u) := (L.adapted u).mono (𝓕.le u) le_rfl
  have hV : Measurable V := measurable_pi_lambda V (fun u => (hmX (s+u)).sub (hmX s))
  have hW : Measurable W := measurable_pi_lambda W hmX
  have hHm : Measurable H := hH.mono (𝓕.le s) le_rfl
  have hl := Renaud2019.Parisian.Bridges.deterministicFutureProductPoly P 𝓕 L s H hH
  letI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  calc
    _ = ∫⁻ z, G z ∂(P.map (fun w => (H w,V w))) := (lintegral_map hG (hHm.prodMk hV)).symm
    _ = ∫⁻ z, G z ∂(P.map H).prod (P.map W) := by rw [hl]
    _ = ∫⁻ h, ∫⁻ v, G (h,v) ∂P.map W ∂P.map H := lintegral_prod _ hG.aemeasurable
    _ = ∫⁻ w, ∫⁻ v, G (H w,v) ∂P.map W ∂P :=
      lintegral_map hG.lintegral_prod_right' hHm
    _ = _ := by
      apply lintegral_congr
      intro w
      exact lintegral_map (hG.comp (measurable_const.prodMk measurable_id)) hW
