-- Prove2me | solution 1 for ShiftedSemigroupCore.dualPred_involutive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T07:47:37.936431+00:00
-- url     : https://prove2.me/submissions/04e691aa-82d5-4e45-86f2-d84fdc58e636

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore
theorem solution {A : Nat → Prop} {c : Nat} (hV : ValidShift A c) (a : Nat) :
    dualPred (dualPred A c) c a ↔ A a := by
  obtain ⟨h1, hm, hb⟩ := hV
  unfold dualPred
  constructor
  · rintro (rfl | ⟨h1, h2, h3 | ⟨h4, h5, h6⟩⟩)
    · exact hm
    · have : c - a = c := h3
      omega
    · have : c - (c - a) = a := by omega
      rwa [this] at h6
  · intro ha
    obtain ⟨b1, b2⟩ := hb a ha
    rcases Nat.lt_or_ge a c with h | h
    · right; refine ⟨b1, h, Or.inr ⟨by omega, by omega, ?_⟩⟩
      have : c - (c - a) = a := by omega
      rwa [this]
    · left; omega
