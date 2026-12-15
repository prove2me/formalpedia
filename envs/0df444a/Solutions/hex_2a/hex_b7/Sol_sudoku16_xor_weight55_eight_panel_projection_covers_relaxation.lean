-- Prove2me | solution 1 for sudoku16_xor_weight55_eight_panel_projection_covers_relaxation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:55:59.559813+00:00
-- url     : https://prove2.me/submissions/2528b727-67fa-4a05-b3ac-8e4bd0d59778
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family
import Theorems.hex_c8.hex_33.Thm_sudoku16_xor_weight55_eight_cell_branch_is_exhausted
import Theorems.hex_de.hex_e9.Thm_sudoku16_xor_weight55_projection_outside_eight_cell_branch
open Weight55Exterior Weight55Switch
theorem solution : ∀ a : Nat → Bool, Weight55Exterior.Model a → ∃ t : Fin 397, ExteriorKeys.Matches a t := by
  intro a model
  by_cases h : Anchored a
  · obtain ⟨i,j,s,ag⟩ := sudoku16_xor_weight55_eight_cell_branch_is_exhausted a model h
    refine ⟨entry i j s,?_⟩
    rintro ⟨l,bit,lit⟩
    exact ag ⟨l,(Bool.and_eq_true_iff.mp ((Nat.testBit_and ..).symm ▸ bit)).1,lit⟩
  · obtain ⟨t,_,key⟩ := sudoku16_xor_weight55_projection_outside_eight_cell_branch a model h
    exact ⟨t,key⟩
