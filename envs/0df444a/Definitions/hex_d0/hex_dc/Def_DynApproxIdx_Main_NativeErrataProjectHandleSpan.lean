-- Prove2me | Definitions.hex_d0.hex_dc.Def_DynApproxIdx_Main_NativeErrataProjectHandleSpan
-- name    : DynApproxIdx_Main_NativeErrataProjectHandleSpan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:23.462976+00:00
-- url     : https://prove2.me/theorems/d0dc0c4d-1b46-5422-8919-6b97154a4f17
-- title:
--   Project original entry references and return the actual output span
-- statement:
--   The native program writes the selected source descriptors and publishes the resulting base and size for the next physical consumer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_13.hex_0d.Def_DynApproxIdx_Main_NativeErrataProjectHandle

namespace DynApproxIdx.Main.NativeErrataProjectHandleSpan
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)

def publish := cmds [.set 8 (reg 60),.set 9 (reg 62)]
def program := Cmd.seq NativeErrataProjectHandle.program publish

def Spec : Prop :=
  (∀ (R frame parent rank dest : ℕ) (rows ids : List ℕ) (s : NatState),NativeErrataProjectHandle.Input R frame parent rank dest rows ids s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*ids.length+8 ∧ BEval R program s cost d ∧
      wordsAt d.mem dest (NativeTagProjection.values rows ids) ∧ d.mem 8=dest ∧ d.mem 9=ids.length ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < dest ∨ dest+ids.length ≤ j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataProjectHandleSpan


