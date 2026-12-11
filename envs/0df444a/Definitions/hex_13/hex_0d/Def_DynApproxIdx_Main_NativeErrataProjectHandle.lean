-- Prove2me | Definitions.hex_13.hex_0d.Def_DynApproxIdx_Main_NativeErrataProjectHandle
-- name    : DynApproxIdx_Main_NativeErrataProjectHandle
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:24.136282+00:00
-- url     : https://prove2.me/theorems/130dbf6d-518f-5342-948c-acbe59944df6
-- title:
--   Project a routed rank span into a new physical catalog reference table
-- statement:
--   The program gathers the actual source descriptor pointer for each rank in the selected span, in order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e5.hex_79.Def_DynApproxIdx_Main_NativeErrataPayloadInvoke
import Definitions.hex_80.hex_a4.Def_DynApproxIdx_Main_NativeTagProjection

namespace DynApproxIdx.Main.NativeErrataProjectHandle
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def prepare := cmds [.set 16 (.load (NativeErrataCallFrame.address 13)),.set 17 (reg 8),.set 18 (reg 60),.set 1 (reg 9)]
def program := Cmd.seq prepare NativeTagProjection.program

def Ready (parent ranks dest count : ℕ) (s : NatState) : Prop :=
  s.mem 16=parent ∧ s.mem 17=ranks ∧ s.mem 18=dest ∧ s.mem 1=count

structure Input (R frame parent rank dest : ℕ) (rows ids : List ℕ) (s : NatState) : Prop where
  frameBounds : 128 ≤ frame ∧ frame+13 < R
  regs : s.mem 63=frame ∧ s.mem 8=rank ∧ s.mem 60=dest ∧ s.mem 9=ids.length
  content : s.mem (frame+13)=parent
  fit : parent < R ∧ rank < R ∧ dest < R ∧ ids.length < R
  decode : ∀u,Ready parent rank dest ids.length u → (∀j,128 ≤ j → u.mem j=s.mem j) →
    NativeTagProjection.Input R parent rank dest rows ids u

def Spec : Prop :=
  (∀ (R frame parent rank dest : ℕ) (rows ids : List ℕ) (s : NatState),Input R frame parent rank dest rows ids s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*ids.length+6 ∧ BEval R program s cost d ∧
      wordsAt d.mem dest (NativeTagProjection.values rows ids) ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < dest ∨ dest+ids.length ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataProjectHandle


