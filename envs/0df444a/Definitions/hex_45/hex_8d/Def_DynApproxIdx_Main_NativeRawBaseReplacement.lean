-- Prove2me | Definitions.hex_45.hex_8d.Def_DynApproxIdx_Main_NativeRawBaseReplacement
-- name    : DynApproxIdx_Main_NativeRawBaseReplacement
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:50:32.812223+00:00
-- url     : https://prove2.me/theorems/458d2548-cfc9-5786-a4d1-6e4f104c7c67
-- title:
--   Prepare the physical raw base replacement for a letter edit
-- statement:
--   The native code reads the live raw root and ordinal. It supplies either a fresh singleton record for the interned inserted letter or an empty replacement for deletion.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6b.hex_15.Def_DynApproxIdx_Main_NativeRawBaseEditMeaning

namespace DynApproxIdx.Main.NativeRawBaseReplacement
open RangeTree.RAM SignatureArena NativeOrderedLookup OrderedNameTable
open RangeTree.RAM.Expr (reg)
open NativeLetterIngress (Edit)
open NativeRawBaseEditMeaning (replacement)

def configure := cmds [.set 6 (.load 136),.set 50 (.load 160),.set 52 (reg 45),.set 53 (reg 60)]
def leafArgs := cmds [.set 7 0,.set 8 (reg 46),.set 9 0,.set 10 (reg 56)]
def installLeaf := Cmd.seq (.set 51 (reg 6)) (.set 6 (reg 6+13))
def atLeaf := Cmd.seq leafArgs (.seq leafCmd installLeaf)
def program := Cmd.seq configure (.ifLt 0 (reg 61) atLeaf (.set 51 0))

def used (e : Edit) := 13*e.newLength

structure Input (R B top root i id : ℕ) (e : Edit) (s : NatState) : Prop where
  limits : 160 < top ∧ top+used e<R ∧ B<R ∧ root<R ∧ i<R ∧ id+1<R
  data : s.mem 136=top ∧ s.mem 160=root ∧ s.mem 45=i ∧ s.mem 56=id ∧ s.mem 60=e.oldLength ∧ s.mem 61=e.newLength
  letter : match e with | .insertion a => s.mem 46=a ∧ 0<B ∧ a<B | .deletion => True

def Spec : Prop :=
  (∀ (R B top root i id : ℕ) (e : Edit) (s : NatState),Input R B top root i id e s →
    ∃ (cost : ℕ) (d : NatState),cost≤24 ∧ BEval R program s cost d ∧
      d.mem 6=top+used e ∧ d.mem 50=root ∧ d.mem 52=i ∧ d.mem 53=e.oldLength ∧
      d.mem 51=(if e.newLength=0 then 0 else top) ∧ optionPlaced B R (top+used e) d 51 (replacement e id) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → (j < top ∨ top+used e≤j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeRawBaseReplacement


