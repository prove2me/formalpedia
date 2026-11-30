-- Prove2me | solution 1 for Kyprianou.Ch06.twoClockSurvivalAeZeroCountsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:18:31.668942+00:00
-- url     : https://prove2.me/submissions/6f05e9ad-0de1-4fed-9f26-742385b50729

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_8f.hex_2e.Thm_Kyprianou_Ch06_monotoneCountArrivalAEMeasurableV1
import Theorems.hex_ed.hex_2b.Thm_Kyprianou_Ch06_firstArrivalTwoDisjointJointSurvivalIsZeroCount
import Theorems.hex_05.hex_15.Thm_Kyprianou_Ch06_beforeFirstArrivalImpliesZeroCount

open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For disjoint mark regions the two-clock survival event agrees a.e. with zero counts. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (B D : Set E) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : Disjoint B D) (hFB : n B < ⊤) (hFD : n D < ⊤)
    (s t : NNReal) :
    {w | (s : WithTop NNReal) <
        sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
          {u : NNReal | 0 < u ∧ 0 < N w u B}) ∧
      (t : WithTop NNReal) <
        sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
          {u : NNReal | 0 < u ∧ 0 < N w u D})} =ᵐ[P]
    {w | N w s B = 0 ∧ N w t D = 0} := by
  have hb := monotoneCountArrivalAEMeasurableV1 P
    (fun w u => N w u B) (fun u => hPPP.1 u B hB)
    (hPPP.2.1.mono fun w hw => hw.2.2 B)
  have hd := monotoneCountArrivalAEMeasurableV1 P
    (fun w u => N w u D) (fun u => hPPP.1 u D hD)
    (hPPP.2.1.mono fun w hw => hw.2.2 D)
  apply ae_eq_of_ae_subset_of_measure_ge
  · filter_upwards [hPPP.2.1] with w hw
    intro h
    exact ⟨beforeFirstArrivalImpliesZeroCount N w B (hw.1 B) s h.1,
      beforeFirstArrivalImpliesZeroCount N w D (hw.1 D) t h.2⟩
  · exact (firstArrivalTwoDisjointJointSurvivalIsZeroCount
      P n N hPPP B D hB hD hBD hFB hFD s t).ge
  · exact (hb.nullMeasurableSet_preimage measurableSet_Ioi).inter
      (hd.nullMeasurableSet_preimage measurableSet_Ioi)
  · exact measure_ne_top P _
