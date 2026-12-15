-- Prove2me | solution 1 for sudoku16_xor_weight55_exact_eight_cell_switch_family
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:46:21.381538+00:00
-- url     : https://prove2.me/submissions/3f7cae28-f8ca-46fa-959e-a4fac79b5e83

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family
import Theorems.hex_66.hex_92.Thm_sudoku16_xor_weight55_exterior_catalogue_realized

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
set_option exponentiation.threshold 2048
open Weight55Exterior Weight55Switch

private def label (i : Fin 3) := ([0x81c2, 0x8342, 0xc142] : List Nat)[i.val]!
private theorem geometry : ∀ (i j : Fin 3) (s : Fin (choices i j)),
    board (entry i j s).val = layoutMask i j s ∧
    (∀ q : Fin 8, layout (entry i j s) (seed q.val) = true) ∧
    (∀ b : Fin 16, layout (entry i j s) (Weight55Panels.index 1 b.val) = (label i).testBit b.val) ∧
    (∀ b : Fin 16, layout (entry i j s) (Weight55Panels.index 6 b.val) = (label j).testBit b.val) := by decide +kernel
private theorem seedLt : ∀ q : Fin 8, seed q.val < 256 := by decide +kernel
private theorem bound1 : ∀ b : Fin 16, Weight55Panels.index 1 b.val < 256 := by decide +kernel
private theorem bound6 : ∀ b : Fin 16, Weight55Panels.index 6 b.val < 256 := by decide +kernel
theorem solution : (∀ (i j : Fin 3) (s : Fin (Weight55Switch.choices i j)),
  Weight55Exterior.board (Weight55Switch.entry i j s).val = Weight55Switch.layoutMask i j s ∧
  ∃ a : Nat → Bool, Weight55Exterior.Model a ∧ Weight55Switch.Anchored a ∧
    Weight55Exterior.Agrees a (Weight55Switch.entry i j s) ∧
    Weight55Panels.Matches a 1 (([0x81c2, 0x8342, 0xc142] : List Nat)[i.val]!) ∧
    Weight55Panels.Matches a 6 (([0x81c2, 0x8342, 0xc142] : List Nat)[j.val]!)) ∧
(∀ (i j : Fin 3) (s : Fin (Weight55Switch.choices i j))
   (u v : Fin 3) (r : Fin (Weight55Switch.choices u v)),
   Weight55Switch.layoutMask i j s = Weight55Switch.layoutMask u v r →
   i = u ∧ j = v ∧ s.val = r.val) := by
  constructor
  · intro i j s
    obtain ⟨a,model,ag,eq⟩ := sudoku16_xor_weight55_exterior_catalogue_realized (entry i j s)
    obtain ⟨hm,ha,h1,h6⟩ := geometry i j s
    refine ⟨hm,a,model,?_,ag,?_,?_⟩
    · intro q
      exact (eq ⟨_,seedLt q⟩).trans (ha q)
    · intro q
      exact (eq ⟨_,bound1 q⟩).trans (h1 q)
    · intro q
      exact (eq ⟨_,bound6 q⟩).trans (h6 q)
  · decide +kernel
