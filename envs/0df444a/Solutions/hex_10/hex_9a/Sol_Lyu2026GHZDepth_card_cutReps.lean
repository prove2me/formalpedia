-- Prove2me | solution 1 for Lyu2026GHZDepth.card_cutReps
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:22:46.482969+00:00
-- url     : https://prove2.me/submissions/79ca2837-80b2-440e-ac40-a00f45ae0534

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib
open Lyu2026GHZDepth

open Finset

theorem solution {N : ℕ} (hN : 1 ≤ N) : (cutReps N).card = 2 ^ (N - 1) - 1 := by
  classical
  set z : Fin N := ⟨0, by omega⟩
  have he : cutReps N = ((Finset.univ.erase z).powerset).erase ∅ := by
    ext A
    simp only [cutReps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hne, h0⟩
      refine ⟨hne.ne_empty, fun i hi => Finset.mem_erase.mpr ⟨fun hiz => h0 i (by rw [hiz]) hi, Finset.mem_univ _⟩⟩
    · rintro ⟨hne, hsub⟩
      refine ⟨Finset.nonempty_iff_ne_empty.mpr hne, fun i hi hiA => ?_⟩
      have := (Finset.mem_erase.mp (hsub hiA)).1
      exact this (Fin.ext hi)
  rw [he, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]


