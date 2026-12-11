-- Prove2me | Definitions.hex_e5.hex_79.Def_DynApproxIdx_Main_NativeErrataPayloadInvoke
-- name    : DynApproxIdx_Main_NativeErrataPayloadInvoke
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:42.06193+00:00
-- url     : https://prove2.me/theorems/e579cb1d-c2a9-56e1-abdc-1572e231a303
-- title:
--   Prepare a compact payload call from the loaded weighted rank span
-- statement:
--   Pass the physical rank pointer, row count and bucket depth to the existing payload engine. Restore the serialized allocator fields and offset the three linked outputs by the actual written count.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
import Definitions.hex_34.hex_ab.Def_DynApproxIdx_Main_NativeErrataBucketCopies

namespace DynApproxIdx.Main.NativeErrataPayloadInvoke
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataDivergenceEntries (rowAt vectorAt)

def retain := cmds [.set 38 (reg 8),.set 39 (reg 9),.set 34 (reg 11)]
def headerRegisters : List ℕ := [32,40,8,35,51,52,53,54,55]
def adjust := cmds [.set 51 (reg 51+4*reg 55),.set 52 (reg 52+reg 55),.set 53 (reg 53+reg 54*reg 55)]
def program := Cmd.seq retain (.seq (NativeErrataCallFrame.restore 12 headerRegisters) adjust)

structure Header where
  reference : ℕ
  parent : ℕ
  scratch : ℕ
  edit : ℕ
  rows : ℕ
  links : ℕ
  vectors : ℕ
  stride : ℕ
  written : ℕ

def Header.words (h : Header) : List ℕ :=
  [h.reference,h.parent,h.scratch,h.edit,h.rows,h.links,h.vectors,h.stride,h.written]

def Ready (frame ordered count depth : ℕ) (h : Header) (d : NatState) : Prop :=
  d.mem 63=frame ∧ d.mem 38=ordered ∧ d.mem 39=count ∧ d.mem 34=depth ∧ d.mem 32=h.reference ∧
  d.mem 40=h.parent ∧ d.mem 8=h.scratch ∧ d.mem 35=h.edit ∧ d.mem 51=rowAt h.rows h.written ∧
  d.mem 52=h.links+h.written ∧ d.mem 53=vectorAt h.vectors h.stride h.written ∧ d.mem 54=h.stride ∧ d.mem 55=h.written

def Spec : Prop :=
  (∀ (R frame ordered count depth : ℕ) (h : Header) (s : NatState),
    128 ≤ frame → frame+21 < R → s.mem 63=frame → s.mem 8=ordered → s.mem 9=count → s.mem 11=depth →
    ordered < R → count < R → depth < R → (∀ w∈h.words,w < R) → wordsAt s.mem (frame+12) h.words →
    ∃ d,BEval R program s 15 d ∧ Ready frame ordered count depth h d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataPayloadInvoke


