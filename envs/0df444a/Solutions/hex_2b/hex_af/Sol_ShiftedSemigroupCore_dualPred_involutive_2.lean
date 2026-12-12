-- Prove2me | solution 2 for ShiftedSemigroupCore.dualPred_involutive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:57:11.33906+00:00
-- url     : https://prove2.me/submissions/e92df09a-86f7-47a1-b629-0e7b722cec4e

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {A : Nat → Prop} {c : Nat} (hV : ValidShift A c) (a : Nat) :
    dualPred (dualPred A c) c a ↔ A a := by
  constructor
  · intro h
    cases h with
    | inl heq => rw [heq]; exact hV.hc_mem
    | inr h =>
      rcases h with ⟨h1, hlt, hinner⟩
      cases hinner with
      | inl heq => omega
      | inr hinner2 =>
        have hsub : c - (c - a) = a := by omega
        rw [hsub] at hinner2
        exact hinner2.2.2
  · intro ha
    have hb := hV.hbound a ha
    by_cases heq : a = c
    · exact Or.inl heq
    · right
      refine ⟨hb.1, by omega, Or.inr ⟨by omega, by omega, ?_⟩⟩
      have hsub : c - (c - a) = a := by omega
      rw [hsub]
      exact ha
