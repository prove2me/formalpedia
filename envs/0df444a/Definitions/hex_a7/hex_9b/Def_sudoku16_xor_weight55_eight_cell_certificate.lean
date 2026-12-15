-- Prove2me | Definitions.hex_a7.hex_9b.Def_sudoku16_xor_weight55_eight_cell_certificate
-- name    : sudoku16_xor_weight55_eight_cell_certificate
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:44:48.687941+00:00
-- url     : https://prove2.me/theorems/a79b27c4-b8f0-5ac9-a4d4-f862c9cef5a9
-- title:
--   Eight-cell branch reduced clause database
-- statement:
--   Keep exterior clauses and the 48 matching key blockers. Remove literals made false by the eight prescribed true cells. The certificate appends 11,855 derived clauses.
-- source:
--   Weight-55 kernel certificate, https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba , submission c3f44e16-276e-4239-afc4-23fb38b9f5ca.

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family
import Definitions.hex_8c.hex_fb.Def_sudoku16_xor_weight55_eight_cell_certificate_masks_0
import Definitions.hex_45.hex_6f.Def_sudoku16_xor_weight55_eight_cell_certificate_masks_1
import Definitions.hex_6c.hex_12.Def_sudoku16_xor_weight55_eight_cell_certificate_masks_2
namespace Weight55Switch.RUP
def cut : Nat := 0x2000000000000020002000000000200008000000000000080008000000000800
def tag (i : Nat) : Fin 397 := ⟨Weight55Switch.catalogueIndex (i%48) % 397, Nat.mod_lt _ (by decide)⟩
def blocker (i : Nat) := Weight55Exterior.block (tag i).val &&& ExteriorKeys.keyMask
def raw (j : Nat) : Nat :=
  if j < 20480 then
    let m := Xor55Public.inputDb j
    if m &&& Weight55Exterior.heavy = 0 then m else blocker 0
  else blocker (j-20480)
def inputs (j : Nat) := let m := raw j; m ^^^ (m &&& cut)
def db (j : Nat) : Nat :=
  if j < 20528 then inputs j else
    let n := j - 20528
    let k := n/16
    let w := if k < 256 then pack0 k else if k < 512 then pack1 (k-256) else pack2 (k-512)
    (w >>> (512*(n%16))) % 2^512
def Span (l h : Nat) := ∀ a : Nat → Bool, (∀ j < l, FastRUP.Sat a (db j)) → ∀ j < h, FastRUP.Sat a (db j)
end Weight55Switch.RUP


