-- Prove2me | Definitions.hex_ca.hex_88.Def_DynApproxIdx_Main_NativeScanFrozenSource
-- name    : DynApproxIdx_Main_NativeScanFrozenSource
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:37:22.042106+00:00
-- url     : https://prove2.me/theorems/ca88da3b-f272-5c0f-8e25-0e8735e69466
-- title:
--   Materialize the live records of a frozen anchor source
-- statement:
--   The native RAM scans immutable ordinal references, emits exactly the live current-coordinate records in group order, and preserves the immutable input.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_94.hex_39.Def_DynApproxIdx_Main_NativeFrozenOrdinalEvaluation
import Definitions.hex_fd.hex_35.Def_DynApproxIdx_Main_NativeEmitFrozenRecord
import Definitions.hex_25.hex_8a.Def_DynApproxIdx_Main_MeasuredAnchorArena

namespace DynApproxIdx.Main.NativeScanFrozenSource
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open FrozenAnchorCoordinates (Node operations readTree)
open MeasuredAnchorRAMLookup (encode gapPayload)

def prepare := Cmd.seq (.set 50 (reg 55)) (.set 51 (reg 57))
def advance := Cmd.set 57 (reg 57+1)
def step := Cmd.seq prepare
  (.seq NativeReadFrozenOrdinal.program (.seq NativeEmitFrozenRecord.program advance))
def program := Cmd.whileLt (reg 57) (reg 59) step

def records (node : Node) (rank : ℕ) : List ℕ → List ℕ
  | [] => []
  | ptr::refs =>
    let ((pos,alive),_) := readTree 0 rank node
    NativeEmitFrozenRecord.words pos ptr alive ++ records node (rank+1) refs

structure Input (R h root top src rank dst : ℕ) (node : Node) (refs : List ℕ) (s : NatState) : Prop where
  good : MeasuredSequence.Good operations h node
  heap : MeasuredAnchorArena.placed R top s.mem root (encode gapPayload node)
  heapBefore : top ≤ dst
  sourceBefore : 128 ≤ src ∧ src+rank+refs.length ≤ dst
  arrayFit : dst+2*refs.length+2 < R
  referencesFit : ∀ ptr∈refs,ptr < R
  fields : s.mem 55=root ∧ s.mem 56=src ∧ s.mem 57=rank ∧ s.mem 58=dst ∧ s.mem 59=rank+refs.length
  references : wordsAt s.mem (src+rank) refs

def scratch : List ℕ := [50,51,52,53,54,57,58]
def Spec : Prop :=
  (∀ (R h root top src rank dst : ℕ) (node : Node) (refs : List ℕ) (s : NatState),
    Input R h root top src rank dst node refs s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 1+(10*h+13)*refs.length ∧ BEval R program s cost d ∧
      d.mem 57=rank+refs.length ∧ d.mem 58=dst+(records node rank refs).length ∧
      wordsAt d.mem dst (records node rank refs) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ i,i∉scratch → (i < dst ∨ dst+(records node rank refs).length ≤ i) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeScanFrozenSource


