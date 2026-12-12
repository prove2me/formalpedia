-- Prove2me | Definitions.hex_63.hex_6c.Def_DynApproxIdx_Main_NativeRunRejectedEditFloor
-- name    : DynApproxIdx_Main_NativeRunRejectedEditFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:16:12.111627+00:00
-- url     : https://prove2.me/theorems/636c0900-e0ea-5924-9e05-a2936d0951a0
-- title:
--   Rejected-mode edits preserve a fallback cursor floor
-- statement:
--   The complete rejected-mode edit program retains the existing fallback edit correctness, time, space and memory-image guarantees while proving that the fallback heap cursor after the edit is at least its prior value.
-- source:
--   The raw fallback edit and its bind/refresh frame in Definitions.Def_DynApproxIdx_Main_NativeRunRejectedEdit and Definitions.Def_DynApproxIdx_Main_NativeRawBaseEdit.

import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit

namespace DynApproxIdx.Main.NativeRunRejectedEditFloor
open NativeRunRejectedEdit FixedScaleController NativeLetterIngress SignatureArena
open NativeRawBaseEditMeaning NativeRawBasePublish NativeNumericFormation RangeTree.RAM

/-- The complete rejected-mode edit transition preserves a lower bound on the fallback heap
cursor, in addition to the existing correctness, cost, frame, and memory-image guarantees. -/
def Spec : Prop :=
  (∀ (R B top a b tmp wb mid row rb root i : ℕ) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (e : Edit) (old : OrderedNameTable.Table) (T : List ℕ)
    (s : NatState),
    Input R B top a b tmp wb mid row rb root i t L e old T s →
    ∃ (cost endAt id : ℕ) (d : NatState) (L' : List ParseSymbol),
      cost ≤ duration t (old.map encode) e + 35 + spliceTicks old
        (replacement e id) i e.oldLength ∧
      endAt ≤ top + allocated t e + NativeRawBaseReplacement.used e +
        spliceWords old (replacement e id) i e.oldLength ∧
      endAt ≤ wb ∧ top ≤ endAt ∧ d.mem NativeRejectedHardQuery.flagCell = 1 ∧
      BEval R NativeRunRejectedEdit.program s cost d ∧
      NativeRawBaseEdit.ResultImage R B endAt wb rb i id t L' e old T d ∧
      wordsAt d.mem NativeFallbackEditFrame.base
        [a,b,tmp,d.mem FixedScaleController.directory,rb,wb,mid,row] ∧
      L <+: L' ∧ L'.length ≤ L.length + e.newLength ∧
      d.input = s.input ∧ d.output = s.output ∧
      ∀ j, 128 ≤ j → ¬writes wb rb mid row top endAt id j → d.mem j = s.mem j) ∧
    NativeRunRejectedEdit.program.room

end DynApproxIdx.Main.NativeRunRejectedEditFloor


