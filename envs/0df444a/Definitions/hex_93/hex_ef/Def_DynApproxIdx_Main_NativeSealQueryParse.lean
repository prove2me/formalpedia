-- Prove2me | Definitions.hex_93.hex_ef.Def_DynApproxIdx_Main_NativeSealQueryParse
-- name    : DynApproxIdx_Main_NativeSealQueryParse
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:23:31.419975+00:00
-- url     : https://prove2.me/theorems/93ef15de-601b-5215-8711-6d1ea634bb78
-- title:
--   Finish and classify the transient query parse
-- statement:
--   The RAM reads the actual terminal pattern population and switches to the exact fallback frame if it exceeds one.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7d.hex_93.Def_DynApproxIdx_Main_NativeQueryInputHeader
import Definitions.hex_c5.hex_39.Def_DynApproxIdx_Main_NativeRefreshInverseRegister
import Definitions.hex_71.hex_49.Def_DynApproxIdx_Main_NativeStickyRejection

namespace DynApproxIdx.Main.NativeSealQueryParse
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (header directory)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativeNumericFormation (wordsAt)

def count := Cmd.set 38 (.load (reg 62+1))
def abandon := Cmd.seq NativeSealPermanentEdit.restoreInverse
  (.seq NativeEnterRejectedMode.program NativeQueryInputHeader.restore)
def switchMode := Cmd.ifLt 1 (reg 38) abandon .skip
def program := Cmd.seq count (.seq (NativeStickyRejection.program 38) switchMode)

structure Input (R U H root row pop m tag n k : ℕ) (s : NatState) : Prop where
  scale : 256 ≤ U
  room : 160 < R ∧ 128 ≤ row ∧ row+1 < R ∧ pop < R ∧ root < R
  queries : m < R ∧ tag < R ∧ n < R ∧ k < R
  fields : s.mem (header+5)=H ∧ s.mem (header+7)=U ∧ s.mem directory=root ∧ s.mem flagCell=0
  top : s.mem 62=row ∧ s.mem (row+1)=pop
  saved : s.mem NativeQueryInputHeader.lengthCell=m ∧ s.mem NativeQueryInputHeader.tagCell=tag ∧
    s.mem (header+3)=n ∧ s.mem header=k
  regions : NativeEnterRejectedMode.descriptor U+6 ≤ NativePermanentEditLayout.inverse U H ∧
    NativeEnterRejectedMode.scratch U (NativePermanentEditLayout.inverse U H)+28 < R

def Spec : Prop :=
  (∀ (R U H root row pop m tag n k : ℕ) (s : NatState),Input R U H root row pop m tag n k s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 26 ∧ BEval R program s cost d ∧
      d.mem flagCell=(if 1 < pop then 1 else 0) ∧
      (1 < pop → wordsAt d.mem base (NativeEnterRejectedMode.config U (NativePermanentEditLayout.inverse U H) root) ∧
        d.mem 0=m ∧ d.mem 4=tag ∧ d.mem 5=n ∧ d.mem 6=k) ∧
      (pop ≤ 1 → ∀ j,j≠38 → d.mem j=s.mem j) ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → j≠flagCell → (pop ≤ 1 ∨ j < base ∨ base+8 ≤ j) → d.mem j=s.mem j)) ∧ program.room
end DynApproxIdx.Main.NativeSealQueryParse


