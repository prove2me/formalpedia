-- Prove2me | Definitions.hex_4c.hex_f0.Def_DynApproxIdx_Main_NativeRawBaseEditMonotone
-- name    : DynApproxIdx_Main_NativeRawBaseEditMonotone
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:11:12.247753+00:00
-- url     : https://prove2.me/theorems/4cf01e5d-0b45-5c20-8985-ac320f4dfb06
-- title:
--   Fallback raw edits advance the heap cursor monotonically
-- statement:
--   A fallback raw-text edit rebuilds its dictionary and occurrence structure after the current cursor. Its output cursor never moves below the input cursor, including when a deletion shortens the text.
-- source:
--   The Word-RAM fallback edit construction in Definitions.Def_DynApproxIdx_Main_NativeRawBaseEdit; the proof follows its append addresses before and during the ordered splice.

import Definitions.hex_92.hex_a1.Def_DynApproxIdx_Main_NativeRawBaseEdit

namespace DynApproxIdx.Main.NativeRawBaseEditMonotone
open NativeRawBaseEdit OrderedNameTable SignatureArena

/-- The fallback raw-text edit appends the rebuilt base records after the current heap cursor.
The cursor therefore never moves backwards, even when the edited text becomes shorter. -/
def Spec : Prop :=
  (∀ (R B top wb mid row rb root i : ℕ) (t : Table) (L : List ParseSymbol)
    (e : NativeLetterIngress.Edit) (old : Table) (T : List ℕ) (s : RangeTree.RAM.NatState),
    Setup R B top wb mid row rb root i t L e old T s →
    ∃ (cost endAt id : ℕ) (d : RangeTree.RAM.NatState) (L' : List ParseSymbol),
      cost ≤ NativeLetterIngress.duration t (old.map SignatureArena.encode) e + 29 +
        SignatureArena.spliceTicks old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ∧
      endAt ≤ top + NativeLetterIngress.allocated t e + NativeRawBaseReplacement.used e +
        SignatureArena.spliceWords old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ∧
      top ≤ endAt ∧
      RangeTree.RAM.BEval R program s cost d ∧
      ResultImage R B endAt wb rb i id t L' e old T d ∧
      L <+: L' ∧ L'.length ≤ L.length + e.newLength ∧
      d.input = s.input ∧ d.output = s.output ∧
      (∀ j, 128 ≤ j → j ∉ NativeRawBasePublish.changed → j ≠ FixedScaleController.header + 9 →
        j ≠ FixedScaleController.header + 10 → j ≠ wb + id → j ≠ rb + id →
        (j < top ∨ endAt ≤ j) → (j < mid ∨ mid + 3 ≤ j) → (j < row ∨ row + 6 ≤ j) →
        d.mem j = s.mem j)) ∧ program.room

end DynApproxIdx.Main.NativeRawBaseEditMonotone


