-- Prove2me | Definitions.hex_a8.hex_47.Def_DynApproxIdx_Main_NativeBridgeQuerySidePlane
-- name    : DynApproxIdx_Main_NativeBridgeQuerySidePlane
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:53:32.421775+00:00
-- url     : https://prove2.me/theorems/a847a461-0236-5403-9f73-a592a528803d
-- title:
--   Transfer exact query sides to the tree construction band
-- statement:
--   The RAM reads the real descriptors and side pointers, then sets the sides in a separate band used by the measured builder.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6c.hex_35.Def_DynApproxIdx_Main_NativeScatterNamedPlane
import Definitions.hex_72.hex_75.Def_DynApproxIdx_Main_NativeRunSampledQueryDirectory

namespace DynApproxIdx.Main.NativeBridgeQuerySidePlane
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def bind := Cmd.seq (NativeErrataCallFrame.restore 0 [14])
  (.seq (NativeErrataCallFrame.restore 15 [13]) (.seq (.set 60 (reg 59)) (.set 59 (reg 61))))
def program (copy : Bool) := Cmd.seq bind (NativeScatterNamedPlane.program copy)
def regs : List ℕ := [13,14,15,55,59,60]

structure Input (R f q src dst N : ℕ) (copy : Bool) (ids : List ℕ) (words : ℕ→ℕ) (s : NatState) : Prop where
  room : 128 ≤ f ∧ f+16 < R ∧ 128 ≤ q ∧ 128 ≤ src ∧ 128 ≤ dst ∧
    q+6*ids.length < R ∧ src+N < R ∧ dst+N < R
  fields : s.mem 63=f ∧ s.mem f=dst ∧ s.mem (f+15)=src ∧ s.mem 61=q ∧ s.mem 59=q+6*ids.length
  separation : NativePatchRelay.sep q (6*ids.length) dst N ∧ NativePatchRelay.sep src N dst N
  packet : NativeScatterNamedPlane.records q ids s.mem
  bits : ∀id∈ids,id<N ∧ words id<R ∧ (if copy then s.mem (src+id)=words id else words id=0)

def Spec : Prop :=
  (∀ (R f q src dst N : ℕ) (copy : Bool) (ids : List ℕ) (words : ℕ→ℕ) (s : NatState),
    Input R f q src dst N copy ids words s →
    ∃ d,BEval R (program copy) s (5*ids.length+5) d ∧
      d.mem 59=q+6*ids.length ∧ d.mem 61=q ∧ d.mem 63=f ∧
      (∀id∈ids,d.mem (dst+id)=words id) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉regs → (∀id∈ids,i≠dst+id) → d.mem i=s.mem i) ∧
  ∀copy,(program copy).room
end DynApproxIdx.Main.NativeBridgeQuerySidePlane


