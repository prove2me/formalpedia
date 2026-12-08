-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.no_dividend_ruin_is_chapter_eight_lower_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:53:20.906754+00:00
-- url     : https://prove2.me/submissions/a1856491-21e1-4590-873f-60234c296219

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : 0 ≤ x) (w : Ω) :
    (ruinTime X x (fun _ _ => 0) w : WithTop ℝ≥0) =
      Kyprianou.Ch08.tauMinus X.X (-x) w := by
  unfold ruinTime Kyprianou.Ch08.tauMinus
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, _, rfl, ht⟩
    have H : riskProcess X x (fun _ _ => 0) t w < 0 := by
      unfold riskProcess
      linarith
    exact (iInf_le _ t).trans (iInf_le _ H)
  · apply le_iInf
    intro t
    apply le_iInf
    intro H
    have ht : X.X t w < -x := by
      unfold riskProcess at H
      linarith
    have hp : 0 < t := by
      by_contra! h
      rw [le_antisymm h bot_le, X.X_zero] at ht
      linarith
    exact sInf_le ⟨t,hp,rfl,ht⟩
