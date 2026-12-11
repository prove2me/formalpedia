-- Prove2me | Definitions.hex_fd.hex_35.Def_DynApproxIdx_Main_NativeEmitFrozenRecord
-- name    : DynApproxIdx_Main_NativeEmitFrozenRecord
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:33:44.494782+00:00
-- url     : https://prove2.me/theorems/fd35c8a7-4f5f-5f07-a4bd-df0de51048a7
-- title:
--   Append one exact live frozen anchor to a compaction bank
-- statement:
--   The native command appends the current coordinate and original stored reference when the ordinal is live.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation
import Definitions.hex_15.hex_09.Def_DynApproxIdx_Main_NativeReadFrozenOrdinal

namespace DynApproxIdx.Main.NativeEmitFrozenRecord
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def reference := Expr.load (reg 56+reg 57)
def append := Cmd.seq (.store (reg 58) (reg 53))
  (.seq (.store (reg 58+1) reference) (.set 58 (reg 58+2)))
def program := Cmd.ifLt 0 (reg 54) append .skip

def words (position ptr : ℕ) (active : Bool) := if active then [position,ptr] else []
structure Input (R src rank dst position ptr : ℕ) (active : Bool) (s : NatState) : Prop where
  region : 128 ≤ src ∧ 128 ≤ dst ∧ src+rank < R ∧ dst+2 < R ∧ (src+rank < dst ∨ dst+2 ≤ src+rank)
  values : position < R ∧ ptr < R
  fields : s.mem 53=position ∧ s.mem 54=(if active then 1 else 0) ∧ s.mem 56=src ∧
    s.mem 57=rank ∧ s.mem 58=dst ∧ s.mem (src+rank)=ptr

def Spec : Prop :=
  (∀ (R src rank dst position ptr : ℕ) (active : Bool) (s : NatState),Input R src rank dst position ptr active s →
    ∃ (cost : ℕ) (d : NatState),cost≤4 ∧ BEval R program s cost d ∧
      d.mem 58=dst+(words position ptr active).length ∧ wordsAt d.mem dst (words position ptr active) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i≠58 → (i < dst ∨ dst+(words position ptr active).length ≤ i) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeEmitFrozenRecord


