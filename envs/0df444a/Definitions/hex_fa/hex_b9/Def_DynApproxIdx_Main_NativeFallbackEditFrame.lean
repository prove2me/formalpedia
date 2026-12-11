-- Prove2me | Definitions.hex_fa.hex_b9.Def_DynApproxIdx_Main_NativeFallbackEditFrame
-- name    : DynApproxIdx_Main_NativeFallbackEditFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:57:30.457107+00:00
-- url     : https://prove2.me/theorems/fab95ac3-ba76-5a5a-b2b6-4d785d96a489
-- title:
--   Bind and refresh the shared raw fallback frame
-- statement:
--   The native edit loads its four physical plane pointers from the shared configuration. After root publication it copies the actual live directory root into the query frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput
import Definitions.hex_92.hex_a1.Def_DynApproxIdx_Main_NativeRawBaseEdit

namespace DynApproxIdx.Main.NativeFallbackEditFrame
open RangeTree.RAM
open FixedScaleController (directory)
open NativeNumericFormation (wordsAt)

def base : ℕ := 141
def rootCell := base+3
def editRegisters : List ℕ := [48,47,58,59]
def bind := Cmd.seq (.set 63 (.lit base)) (NativeErrataCallFrame.restore 4 editRegisters)
def refresh := Cmd.store (.lit rootCell) (.load (.lit directory))

def Spec : Prop :=
  (∀ (R rb wb mid row : ℕ) (s : NatState), directory < R →
    (∀ n∈[rb,wb,mid,row],n<R) → wordsAt s.mem (base+4) [rb,wb,mid,row] →
    ∃ d, BEval R bind s 5 d ∧ d.mem 48=rb ∧ d.mem 47=wb ∧ d.mem 58=mid ∧ d.mem 59=row ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉63::editRegisters → d.mem j=s.mem j) ∧
  (∀ (R a b tmp rw wb mid row root : ℕ) (s : NatState),directory < R → root<R → s.mem directory=root →
    (∀i : Fin 8, i.val≠3 → s.mem (base+i)=([a,b,tmp,0,rw,wb,mid,row] : List ℕ)[i.val]!) →
    ∃ d, BEval R refresh s 1 d ∧ wordsAt d.mem base [a,b,tmp,root,rw,wb,mid,row] ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠rootCell → d.mem j=s.mem j) ∧
  bind.room ∧ refresh.room
end DynApproxIdx.Main.NativeFallbackEditFrame


