-- Prove2me | Definitions.hex_71.hex_28.Def_sudoku16_xor_clause_model
-- name    : sudoku16_xor_clause_model
-- status  : Definition
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T14:47:20.310141+00:00
-- url     : https://prove2.me/theorems/7128701c-313b-5258-8d40-e12283d4abbf
-- title:
--   Satisfaction of a clause in the 81-clue Sudoku certificate
-- statement:
--   For a proposed truth assignment on the 256 clue locations, this predicate says that the indexed clause has a true literal. Bits 0 through 255 encode positive literals, and bits 256 through 511 encode the corresponding negative literals. The index is zero-based throughout. The empty clause has no satisfying assignment.
-- source:
--   Finite deduction certificate for https://prove2.me/theorems/c95955ea-4853-5294-9523-0b5f1ca7d320

import Definitions.hex_3b.hex_25.Def_sudoku16_xor_clause_masks_0_6143
import Definitions.hex_51.hex_2a.Def_sudoku16_xor_clause_masks_6144_12287
import Definitions.hex_5e.hex_7c.Def_sudoku16_xor_clause_masks_12288_18431
import Definitions.hex_0a.hex_a0.Def_sudoku16_xor_clause_masks_18432_24575
import Definitions.hex_cc.hex_29.Def_sudoku16_xor_clause_masks_24576_30719
import Definitions.hex_90.hex_42.Def_sudoku16_xor_clause_masks_30720_31861
namespace Sudoku81.Plain
def literal (p : Nat → Prop) (i : Nat) : Prop := if i < 256 then p i else ¬p (i-256)
def Holds (p : Nat → Prop) (c : Nat) : Prop := ∃ i < 512, c.testBit i = true ∧ literal p i
def get (i : Nat) : Nat :=
  if i < 6144 then sudoku16_xor_clause_masks_0_6143 i else
  if i < 12288 then sudoku16_xor_clause_masks_6144_12287 i else
  if i < 18432 then sudoku16_xor_clause_masks_12288_18431 i else
  if i < 24576 then sudoku16_xor_clause_masks_18432_24575 i else
  if i < 30720 then sudoku16_xor_clause_masks_24576_30719 i else
  sudoku16_xor_clause_masks_30720_31861 i
end Sudoku81.Plain
def sudoku16_xor_clause_model (p : Nat → Prop) (i : Nat) : Prop := Sudoku81.Plain.Holds p (Sudoku81.Plain.get i)


