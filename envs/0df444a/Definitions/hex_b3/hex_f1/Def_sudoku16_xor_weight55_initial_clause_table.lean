-- Prove2me | Definitions.hex_b3.hex_f1.Def_sudoku16_xor_weight55_initial_clause_table
-- name    : sudoku16_xor_weight55_initial_clause_table
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T21:55:19.770778+00:00
-- url     : https://prove2.me/theorems/b3f1240a-7349-5f45-ab74-c970a2ec6b7e
-- title:
--   Initial clause table for the weight-55 refutation
-- statement:
--   The 16,854 initial clauses used by the trimmed weight-55 refutation, indexed from zero using the shared packed clause pages.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_79.hex_97.Def_sudoku16_xor_weight55_clause_masks_000
import Definitions.hex_c0.hex_e9.Def_sudoku16_xor_weight55_clause_masks_001
import Definitions.hex_a4.hex_1a.Def_sudoku16_xor_weight55_clause_masks_002
import Definitions.hex_79.hex_3d.Def_sudoku16_xor_weight55_clause_masks_003
import Definitions.hex_c2.hex_e1.Def_sudoku16_xor_weight55_clause_masks_004

namespace Xor55Public
def inputDb (n : Nat) : Nat :=
  let k := n >>> 12
  let j := (n >>> 4) % 256
  let word := if k < 2 then (if k = 0 then block0 j else block1 j) else if k = 2 then block2 j else if k = 3 then block3 j else block4 j
  (word >>> (512*(n%16))) % (2^512)
end Xor55Public


