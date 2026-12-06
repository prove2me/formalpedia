-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceLowPutThresholdV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:20:33.930393+00:00
-- url     : https://prove2.me/submissions/de7a20a2-623e-4eb5-8451-61866a7e34b5

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame
import Theorems.hex_ab.hex_05.Thm_Kyprianou_Ch09_Games_sourceBVExponentStrictlyExceedsMeanV1
import Theorems.hex_72.hex_b8.Thm_Kyprianou_Ch09_Games_sourceZeroMcKeanRatioV1
import Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
import Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
import Theorems.hex_fa.hex_35.Thm_Kyprianou_Ch09_Games_putLowPenaltyThresholdUniqueV1

open Set MeasureTheory Kyprianou.Ch09.B1 Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

/-- Below the critical premium the actual bounded-variation scale has a
unique lower barrier satisfying the premium equation. This analytic
statement does not choose a terminal payoff. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K δ : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P)
    (hM : 0 < (∫ w, S 1 w ∂P) ∧ (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hK : 0 < K) (hδ : 0 < δ) (hW : IsScale ψ 0 W) :
    let p := d - ∫ w, S 1 w ∂P
    δ < gameCriticalPenalty K p (ψ 1) W →
      ∃! z, gameLowerBarrier K p (ψ 1) < z ∧ z < Real.log K ∧ gamePenaltyAt K (ψ 1) z W = δ := by
  intro p hSmall
  have hp : 0 < p := sub_pos.mpr hM.2
  have hPr : p < ψ 1 :=
    sourceBVExponentStrictlyExceedsMeanV1 P X S ψ d Jm hBV hMean hM.1
  obtain ⟨_,_,_,hCDF⟩ := sourceZeroMcKeanRatioV1 P F X S ψ W d Jm hX hBV hMean hM.2 hψ hW
  change ∀ t : ℝ, 0 ≤ t → P.real {w | -pathInfAt X ⊤ w ≤ t} = p * W t at hCDF
  have hMon : MonotoneOn W (Ici 0) := by
    intro a ha b hb hab
    apply (mul_le_mul_iff_of_pos_left hp).1
    rw [← hCDF a ha,← hCDF b hb]
    exact measureReal_mono (fun w hw => hw.trans hab)
  have hSlope := sourceBVExponentSlopeAtInfinityV2 Jm ψ d hBV.2.2.2.2.2
  have h0 := sourceScaleOriginFromAsymptoticSlopeV1 ψ 0 d W hBV.1 hW hMon hSlope
  have hPos (y : ℝ) (hy : 0 ≤ y) : 0 < W y := by
    have hPos0 : 0 < W 0 := h0 ▸ one_div_pos.mpr hBV.1
    exact hPos0.trans_le (hMon (show (0 : ℝ) ∈ Ici 0 by simp) hy hy)
  exact putLowPenaltyThresholdUniqueV1 K p (ψ 1) δ W hK hp hPr hδ hW.2.2.1 hPos hSmall
