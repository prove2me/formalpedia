-- Prove2me | solution 1 for seed_bb1_collatz_four_one_descent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:11:11.369662+00:00
-- url     : https://prove2.me/submissions/286b949a-3dca-4769-94c4-4647390d78a4

import Mathlib
import Definitions.hex_ff.hex_cd.Def_seed_bb1_progress_core
open SeedBB1Progress

theorem solution (k : Nat) (hk : 0 < k) :
    (step^[3]) (4*k+1) < 4*k+1 := by
  have h1 : step (4*k+1) = 12*k+4 := by
    unfold step; rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨2*k, by ring⟩)]; ring
  have h2 : step (12*k+4) = 6*k+2 := by
    unfold step; rw [if_pos ⟨6*k+2, by ring⟩]; omega
  have h3 : step (6*k+2) = 3*k+1 := by
    unfold step; rw [if_pos ⟨3*k+1, by ring⟩]; omega
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [h1, h2, h3]; omega
