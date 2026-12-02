-- Prove2me | Definitions.hex_74.hex_72.Def_sudoku16_xor_85_witness_clause_model
-- name    : sudoku16_xor_85_witness_clause_model
-- status  : Definition
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T19:54:38.667503+00:00
-- url     : https://prove2.me/theorems/7472faca-bbdc-5b56-9783-177e1d9d0e23
-- title:
--   Clause satisfaction in the 85-clue Sudoku uniqueness certificate
-- statement:
--   This predicate says that a truth assignment satisfies the indexed clause of the finite uniqueness certificate. The 4,096 Boolean variables are the possible cell-symbol assignments. The indexed table encodes signed literals and also includes the derived clauses needed to reach a contradiction.
-- source:
--   Finite uniqueness certificate for the displayed puzzle, https://prove2.me/theorems/ab12edb3-3746-5184-8e5e-c6694d72879e

import Definitions.hex_84.hex_ee.Def_sudoku16_xor_85_witness_clause_data_0_8191
import Definitions.hex_4a.hex_19.Def_sudoku16_xor_85_witness_clause_data_8192_16383
import Definitions.hex_a3.hex_a0.Def_sudoku16_xor_85_witness_clause_data_16384_24362

namespace Witness85
def literal (p : Nat → Prop) (i : Nat) : Prop := if i < 4096 then p i else ¬p (i-4096)
def Holds (p : Nat → Prop) (c : Nat) : Prop := ∃ i < 8192, c.testBit i = true ∧ literal p i
private def block (k : Nat) := if k < 1024 then sudoku16_xor_85_witness_clause_data_0_8191 k else if k < 2048 then sudoku16_xor_85_witness_clause_data_8192_16383 k else sudoku16_xor_85_witness_clause_data_16384_24362 k
private def decode : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x =>
    let d := x % 16384
    if d=0 then 0 else (1 <<< (d-1)) ||| decode n (x >>> 14)
def get (i : Nat) :=
  let w := block (i/8)
  let pos := (w >>> (12*(i%8))) % 4096
  decode 257 (w >>> (96+14*pos))
end Witness85
def sudoku16_xor_85_witness_clause_model (p : Nat → Prop) (i : Nat) := Witness85.Holds p (Witness85.get i)


