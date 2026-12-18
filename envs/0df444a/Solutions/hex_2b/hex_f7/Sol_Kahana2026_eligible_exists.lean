-- Prove2me | solution 1 for Kahana2026.eligible_exists
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:21:38.799985+00:00
-- url     : https://prove2.me/submissions/b173c87a-01fc-4eac-a949-409128b987b5

import Theorems.hex_35.hex_28.Thm_Kahana2026_turn_partition
import Theorems.hex_4a.hex_c6.Thm_Kahana2026_eligible_of_turns
import Mathlib

open Kahana2026

theorem solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a) :
    ∃ c : Outcome A, Eligible u c := by
  obtain ⟨B, hsub, hdisj, hcover, hval⟩ := turn_partition u hu
  exact eligible_of_turns u hu B hsub hdisj hcover hval
