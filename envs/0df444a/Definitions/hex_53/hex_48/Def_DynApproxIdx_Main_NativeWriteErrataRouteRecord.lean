-- Prove2me | Definitions.hex_53.hex_48.Def_DynApproxIdx_Main_NativeWriteErrataRouteRecord
-- name    : DynApproxIdx_Main_NativeWriteErrataRouteRecord
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:48:17.030131+00:00
-- url     : https://prove2.me/theorems/53487731-4148-5dd7-8fa1-3a1478601e61
-- title:
--   Write the physical route row at the current weighted node
-- statement:
--   The static builder publishes the five words read by the native return path at the exact node rank and preserves the caller frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_80.hex_72.Def_DynApproxIdx_Main_NativeErrataRouteRecord

namespace DynApproxIdx.Main.NativeWriteErrataRouteRecord
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeErrataRouteRecord (Record row slots address bind)
open NativeNumericFormation (wordsAt)

def program := Cmd.seq bind (.seq (NativeErrataCallFrame.save 0 slots) (.set 63 (reg 32)))

def Spec : Prop :=
  (∀ (R base dir nodeCount rank : ℕ) (s : NatState) (data : Record),
    128 ≤ dir → base+4*nodeCount < R → dir+5*nodeCount < R → rank < nodeCount →
    s.mem 8=base+4*rank → s.mem 14=base → s.mem 15=dir → s.mem 63<R →
    slots.map s.mem=data.words → (∀v∈data.words,v < R) →
    ∃ d,BEval R program s 8 d ∧ wordsAt d.mem (row dir rank) data.words ∧ d.mem 63=s.mem 63 ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀i,i≠32 → (i < row dir rank ∨ row dir rank+5 ≤ i) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeWriteErrataRouteRecord


