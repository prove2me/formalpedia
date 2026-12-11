-- Prove2me | Definitions.hex_95.hex_28.Def_DynApproxIdx_Main_NativeErrataPayloadCommit
-- name    : DynApproxIdx_Main_NativeErrataPayloadCommit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:20.585641+00:00
-- url     : https://prove2.me/theorems/9528b88e-0631-5d07-8225-699177c9c874
-- title:
--   Commit a transformed physical bucket and advance its packed output cursor
-- statement:
--   Serialize the actual tag, output reference start and emitted population. Advance by the actual width returned by the payload routine.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e5.hex_79.Def_DynApproxIdx_Main_NativeErrataPayloadInvoke

namespace DynApproxIdx.Main.NativeErrataPayloadCommit
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataCallFrame (address)

def controls : List ℕ := [56,57,58]
def record (table i : ℕ) := table+3*i

def publish := cmds [.set 59 (reg 56+3*reg 57),.store (reg 59) (reg 58),.store (reg 59+1) (reg 52),
  .store (reg 59+2) (reg 50),.store (NativeErrataCallFrame.address 20) (reg 55+reg 50)]
def program := Cmd.seq (NativeErrataCallFrame.restore 21 controls) publish

def Spec : Prop :=
  (∀ (R frame table i key dest old width : ℕ) (s : NatState),
    128 ≤ frame → frame+24 < R → 128 ≤ table → record table i+3 < R →
    (record table i+3 ≤ frame ∨ frame+24 ≤ record table i) →
    key < R → dest < R → old+width < R → s.mem 63=frame → s.mem 52=dest → s.mem 55=old → s.mem 50=width →
    wordsAt s.mem (frame+21) [table,i,key] →
    ∃ d,BEval R program s 8 d ∧ wordsAt d.mem (record table i) [key,dest,width] ∧
      d.mem (frame+20)=old+width ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+20 → (j < record table i ∨ record table i+3 ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataPayloadCommit


