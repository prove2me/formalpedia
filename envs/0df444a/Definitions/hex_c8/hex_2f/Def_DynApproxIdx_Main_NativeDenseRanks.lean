-- Prove2me | Definitions.hex_c8.hex_2f.Def_DynApproxIdx_Main_NativeDenseRanks
-- name    : DynApproxIdx_Main_NativeDenseRanks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:33:00.546936+00:00
-- url     : https://prove2.me/theorems/c82faa32-d25d-5a4a-a4c1-01e8fa23cb37
-- title:
--   Initialize a physical array of dense row ranks
-- statement:
--   The RAM stores each row’s zero-based rank in its array cell, with linear execution cost and no writes outside the destination and cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

namespace DynApproxIdx.Main.NativeDenseRanks
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def iteration := Cmd.seq (.store (reg 17+reg 62) (reg 62)) (incr 62)
def loop := Cmd.whileLt (reg 62) (reg 1) iteration
def program := Cmd.seq (.set 62 0) loop

def Spec : Prop :=
  (∀ (R base n : ℕ) (s : NatState),128 ≤ base → base+n < R → s.mem 17=base → s.mem 1=n →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*n+2 ∧ BEval R program s cost d ∧ wordsAt d.mem base (List.range n) ∧
      d.mem 62=n ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j≠62 → (j < base ∨ base+n ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeDenseRanks


