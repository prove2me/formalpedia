-- Prove2me | Definitions.hex_92.hex_a1.Def_DynApproxIdx_Main_NativeRawBaseEdit
-- name    : DynApproxIdx_Main_NativeRawBaseEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:55:59.061677+00:00
-- url     : https://prove2.me/theorems/92a12bd8-002f-553c-87bb-7f64cb8e8578
-- title:
--   Maintain the exact raw text through a native letter edit
-- statement:
--   The native edit interns the letter or reads its deletion ordinal, splices the live raw tree, and publishes the new root and length. It preserves the exact spelling, name planes, and surrounding live heap.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f3.hex_eb.Def_DynApproxIdx_Main_NativeRawBasePublish
import Definitions.hex_c8.hex_2c.Def_DynApproxIdx_Main_NativeSignatureHeapFrame

namespace DynApproxIdx.Main.NativeRawBaseEdit
open RangeTree.RAM SignatureArena SignatureProvenance OrderedNameTable MeasuredSequence
open NativeLetterIngress (Edit Input Result entries highAt rootAt inverseAt allocated duration)
open NativeRawBaseEditMeaning (replacement edited)
open NativePatchRelay (widthPlane)
open NumericParsePass (models spells)
open FixedScaleController (header directory)

def program := Cmd.seq NativeLetterIngress.program
  (.seq NativeRawBaseReplacement.program (.seq nativeSplice NativeRawBasePublish.program))

structure Setup (R B top wb mid row rb root i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (s : NatState) : Prop where
  ingress : Input R B top wb mid row rb root i t L e (old.map encode) T s
  sound : Sound orderOps old
  count : optCount old=T.length
  highBase : highAt s root (old.map encode)
  fits : e.radix B<R ∧ T.length+1<R
  reserve : ∀id<L.length+1, top+allocated t e+NativeRawBaseReplacement.used e+
    spliceWords old (replacement e id) i e.oldLength≤wb

def ResultImage (R B top wb rb i id : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit) (old : Table)
    (T : List ℕ) (u : NatState) : Prop :=
  let now:=(e.operation i).apply T
  let base:=(edited e old i id).map encode
  u.mem (header+8)=top ∧ u.mem (header+3)=now.length ∧ u.mem (header+10)=e.radix B ∧
  rootAt (e.radix B) R top u (u.mem directory) base ∧ highAt u (u.mem directory) base ∧
  Sound orderOps (edited e old i id) ∧ spells L ((entries base).map Prod.snd) (now.map ParseSymbol.letter) ∧
  models (e.dictionary t) L ∧ inverseAt rb u.mem L ∧ widthPlane wb u.mem L ∧
  rootAt (e.radix B) R top u (u.mem (header+9)) ((e.dictionary t).map encode) ∧
  highAt u (u.mem (header+9)) ((e.dictionary t).map encode)

def Spec : Prop :=
  (∀ (R B top wb mid row rb root i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (old : Table) (T : List ℕ) (s : NatState),Setup R B top wb mid row rb root i t L e old T s →
    ∃ (cost endAt id : ℕ) (d : NatState) (L' : List ParseSymbol),
      cost≤duration t (old.map encode) e+29+spliceTicks old (replacement e id) i e.oldLength ∧
      endAt≤top+allocated t e+NativeRawBaseReplacement.used e+spliceWords old (replacement e id) i e.oldLength ∧
      BEval R program s cost d ∧ ResultImage R B endAt wb rb i id t L' e old T d ∧
      L <+: L' ∧ L'.length≤L.length+e.newLength ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → j∉NativeRawBasePublish.changed → j≠header+9 → j≠header+10 → j≠wb+id → j≠rb+id →
        (j < top ∨ endAt≤j) → (j < mid ∨ mid+3≤j) → (j < row ∨ row+6≤j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeRawBaseEdit


