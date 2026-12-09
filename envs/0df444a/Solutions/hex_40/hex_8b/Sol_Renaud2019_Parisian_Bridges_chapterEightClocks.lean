-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.chapterEightClocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:36.408195+00:00
-- url     : https://prove2.me/submissions/02eba713-718f-4665-b7dd-a38f87d2a550

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x a : ℝ) (hx : 0 ≤ x) (hxa : x ≤ a) (ω : Ω) :
    (tauPlus (shifted L.X x) a ω : ℝ≥0∞) = twoSidedExitUpTimeCorrected L (a-x) ω ∧
    (tauMinus (shifted L.X x) 0 ω : ℝ≥0∞) = twoSidedExitDownTimeCorrected L (-x) ω := by
  constructor
  · unfold tauPlus twoSidedExitUpTimeCorrected
    apply le_antisymm
    · apply le_iInf
      intro t
      apply le_iInf
      intro ht
      have ht0 : 0 < t := by
        by_contra! h
        have htz : t = 0 := le_antisymm h bot_le
        rw [htz,L.X_zero] at ht
        linarith
      exact sInf_le ⟨t,ht0,rfl,by unfold shifted; linarith⟩
    · apply le_sInf
      rintro _ ⟨t,ht,rfl,ht'⟩
      exact iInf_le_of_le t (iInf_le_of_le (by unfold shifted at ht'; linarith) le_rfl)
  · unfold tauMinus twoSidedExitDownTimeCorrected
    apply le_antisymm
    · apply le_iInf
      intro t
      apply le_iInf
      intro ht
      have ht0 : 0 < t := by
        by_contra! h
        have htz : t = 0 := le_antisymm h bot_le
        rw [htz,L.X_zero] at ht
        linarith
      exact sInf_le ⟨t,ht0,rfl,by unfold shifted; linarith⟩
    · apply le_sInf
      rintro _ ⟨t,ht,rfl,ht'⟩
      exact iInf_le_of_le t (iInf_le_of_le (by unfold shifted at ht'; linarith) le_rfl)
