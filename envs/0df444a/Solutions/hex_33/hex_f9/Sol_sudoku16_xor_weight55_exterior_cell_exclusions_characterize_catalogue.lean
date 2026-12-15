-- Prove2me | solution 1 for sudoku16_xor_weight55_exterior_cell_exclusions_characterize_catalogue
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:09:11.553461+00:00
-- url     : https://prove2.me/submissions/a4f59479-1360-430b-9e53-57a525f623ca

import Theorems.hex_7c.hex_1c.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_forced
import Theorems.hex_bd.hex_0a.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_0
import Theorems.hex_f6.hex_83.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_1
import Theorems.hex_45.hex_da.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_2
import Theorems.hex_08.hex_b4.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_3
import Theorems.hex_56.hex_9b.Thm_sudoku16_xor_weight55_eight_panels_force_exterior_layout
import Definitions.hex_36.hex_a6.Def_sudoku16_xor_weight55_exterior_cell_exclusions

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
set_option exponentiation.threshold 2048
open ExteriorCellExclusions Weight55Exterior

private def siteMask (k : Nat) : Nat :=
  (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 0x100004000000001014000000000000000100000000000001004000000000000000004000000000004000000000000000400000000000004000 else 0x100044000400000000404000040500000000040000000000000400000504000000001100500000000011100041411000000041000100000000454400400404) else (if k < 3 then 0x4000010000050000000010054400000001004000000001000000004004110000000000000050000000000000411000004000010000004000000100000544 else 0x1000000000000010000000100000000040000000000000000410010100000001100000000000000000000101000000040000000000000010041000104)) else (if k < 6 then (if k < 5 then 0x440040000400000400000000004000001400140044000050000000000000000041001100410000501000000000000000050005000000000004 else 0x40400000450000000000000000000010415400044400100000000000000000000011000141000000001000000000000440050000040000000004) else (if k < 7 then 0x11000000400000000000000000000000510000004000000000000000000000000000000010000000000000000000000001000000050000 else 0x4511005000000441000000000000000054000011000000110000000000000000410000000000400000000000000000000000004100000040))) else (if k < 12 then (if k < 10 then (if k < 9 then 0x1000041440100000000000000000000000001105041100000000000000000000000040414110001000000000000000000000000504400004 else 0x1000000000000000000000000000000500040000000000000000000000000001000000000000000000000000000000001000000) else (if k < 11 then 0x500000004100000000000000000000000100000014010000000000000000000000000000111000000000000000000000040000000444 else 0x4000504000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000400040000)) else (if k < 14 then (if k < 13 then 0x11000000000000000000000000000000440000000000000000000000000000001100001000000000000000000000000000000004 else 0x1400000000000000000000000000000001000000000000000000000000000000000000) else (if k < 15 then 0x510000000000000000000000000000000000000000000000000000000000000040 else 0x100000000000000000000000000000001000000000000000000000000000000004))))

private def gap (q : Nat) := (right q-left q)/4
private theorem membership : ∀ q : Fin 256,
    gap q.val < 16 ∧ 2 * right q.val = 2*left q.val + 8*gap q.val ∧
      (siteMask (gap q.val)).testBit (2*left q.val) = true := by decide +kernel
private theorem covers : ∀ (t : Fin 397) (k : Fin 16),
    siteMask k.val &&& (block t.val ||| (block t.val >>> (8*k.val))) = siteMask k.val := by decide +kernel
private theorem excluded {a t} (ag : Agrees a t) (q : Fin 256) : Excludes a q.val := by
  rintro ⟨x,y⟩
  obtain ⟨lt,delta,mem⟩ := membership q
  have eq := congrArg (fun m : Nat => m.testBit (2*left q.val)) (covers t ⟨gap q.val,lt⟩)
  change (_ &&& (_ ||| (_ >>> (8*gap q.val)))).testBit _ = _ at eq
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,mem,Bool.true_and,
    Bool.or_eq_true] at eq
  apply ag
  rcases eq with h|h
  · exact ⟨2*left q.val,h,by simpa [FastRUP.holds] using x⟩
  · exact ⟨2*right q.val,by simpa only [delta,Nat.add_comm] using h,by simpa [FastRUP.holds] using y⟩
private theorem characterize (forced : ∀ a : Nat → Bool, Weight55Exterior.Model a → ∀ i : Fin 29, ExteriorCellExclusions.Excludes a i.val) (caseZero : ∀ a : Nat → Bool, Weight55Exterior.Model a → ExteriorCellExclusions.All a → ExteriorCellExclusions.cube a 0 → ∃ t : Fin 397, ExteriorKeys.Matches a t) (caseOne : ∀ a : Nat → Bool, Weight55Exterior.Model a → ExteriorCellExclusions.All a → ExteriorCellExclusions.cube a 1 → ∃ t : Fin 397, ExteriorKeys.Matches a t) (caseTwo : ∀ a : Nat → Bool, Weight55Exterior.Model a → ExteriorCellExclusions.All a → ExteriorCellExclusions.cube a 2 → ∃ t : Fin 397, ExteriorKeys.Matches a t) (caseThree : ∀ a : Nat → Bool, Weight55Exterior.Model a → ExteriorCellExclusions.All a → ExteriorCellExclusions.cube a 3 → ∃ t : Fin 397, ExteriorKeys.Matches a t) (recover : ∀ (a : Nat → Bool) (t : Fin 397), Weight55Exterior.Model a → ExteriorKeys.Matches a t → Weight55Exterior.Agrees a t) : ∀ a : Nat → Bool, Weight55Exterior.Model a → (ExteriorCellExclusions.Remaining a ↔ ∃ t : Fin 397, Weight55Exterior.Agrees a t) := by
  intro a model
  constructor
  · intro rem
    have good : All a := by
      intro i
      by_cases small : i.val < 29
      · exact forced a model ⟨i.val,small⟩
      · have eq : 29 + (i.val-29) = i.val := by omega
        have h := rem ⟨i.val-29,by omega⟩
        change Excludes a (29+(i.val-29)) at h
        simpa only [eq] using h
    have key : ∃ t : Fin 397, ExteriorKeys.Matches a t := by
      cases h : a 195 <;> cases k : a 199
      · exact caseZero a model good ⟨h,k⟩
      · exact caseTwo a model good ⟨h,k⟩
      · exact caseOne a model good ⟨h,k⟩
      · exact caseThree a model good ⟨h,k⟩
    obtain ⟨t,ht⟩ := key
    exact ⟨t,recover a t model ht⟩
  · rintro ⟨t,ag⟩ i
    exact excluded ag ⟨29+i.val,by omega⟩
theorem solution : ∀ a : Nat → Bool, Weight55Exterior.Model a → (ExteriorCellExclusions.Remaining a ↔ ∃ t : Fin 397, Weight55Exterior.Agrees a t) := characterize sudoku16_xor_weight55_exterior_cell_exclusions_forced sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_0 sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_1 sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_2 sudoku16_xor_weight55_exterior_cell_exclusions_panel15_case_3 sudoku16_xor_weight55_eight_panels_force_exterior_layout
