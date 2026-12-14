-- Prove2me | Definitions.hex_08.hex_e7.Def_sudoku16_xor_weight55_panel13_1c82_refutation
-- name    : sudoku16_xor_weight55_panel13_1c82_refutation
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:27:06.636993+00:00
-- url     : https://prove2.me/theorems/08e75b5b-218e-5ac8-b44f-431416a30bda
-- title:
--   Clause table for the weight-55 panel-13 word 0x1c82
-- statement:
--   The verified 20,480-clause prefix, sixteen units fixing one panel word, and 7,874 derived clauses ending in the empty clause. Span preserves satisfaction under the same assignment.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_82.hex_4e.Def_sudoku16_xor_weight55_input_recipe
import Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
import Definitions.hex_5b.hex_c0.Def_sudoku16_xor_weight55_paired_panel_patterns
import Definitions.hex_17.hex_75.Def_sudoku16_xor_weight55_panel13_1c82_refutation_data_0
import Definitions.hex_51.hex_52.Def_sudoku16_xor_weight55_panel13_1c82_refutation_data_1
namespace Exclude1c82
def selectedLit (j : Nat) := 2 * Weight55Panels.index 13 j + (if (0x1c82 : Nat).testBit j then 0 else 1)
def inputs (j : Nat) := if j < 20480 then Xor55Public.inputDb j else 2^(selectedLit (j-20480))
def db (j : Nat) : Nat := if j < 20496 then inputs j else
  let n := j-20496
  let key := n/16
  let word := if key < 256 then pack0 key else pack1 (key-256)
  (word >>> (512*(n%16))) % (2^512)
def Span (lo hi : Nat) := ∀ a : Nat → Bool, (∀ j < lo, FastRUP.Sat a (db j)) → ∀ j < hi, FastRUP.Sat a (db j)
end Exclude1c82


