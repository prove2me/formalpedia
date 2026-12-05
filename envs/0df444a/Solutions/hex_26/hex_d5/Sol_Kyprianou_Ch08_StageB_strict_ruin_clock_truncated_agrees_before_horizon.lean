-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_ruin_clock_truncated_agrees_before_horizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:15:35.213935+00:00
-- url     : https://prove2.me/submissions/65827fdd-c755-4563-a427-c9746b814f08

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Kyprianou.Ch08
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (w : Ω)
    (H : WithTop ℝ≥0) (c : ℝ)
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < H → X t w = Y t w) :
    min (tauMinus X c w) H = min (tauMinus Y c w) H := by
  apply le_antisymm
  · unfold tauMinus
    refine le_min ?_ (min_le_right _ _)
    refine le_sInf ?_
    rintro _ ⟨t, h0, rfl, ht⟩
    by_cases hlt : (t : WithTop ℝ≥0) < H
    · exact (min_le_left _ _).trans (sInf_le ⟨t, h0, rfl, (h t hlt).trans_lt ht⟩)
    · exact (min_le_right _ _).trans (le_of_not_gt hlt)
  · unfold tauMinus
    refine le_min ?_ (min_le_right _ _)
    refine le_sInf ?_
    rintro _ ⟨t, h0, rfl, ht⟩
    by_cases hlt : (t : WithTop ℝ≥0) < H
    · exact (min_le_left _ _).trans (sInf_le ⟨t, h0, rfl, (h t hlt).symm.trans_lt ht⟩)
    · exact (min_le_right _ _).trans (le_of_not_gt hlt)
