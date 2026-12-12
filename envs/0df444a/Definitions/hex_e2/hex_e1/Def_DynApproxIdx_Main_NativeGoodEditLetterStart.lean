-- Prove2me | Definitions.hex_e2.hex_e1.Def_DynApproxIdx_Main_NativeGoodEditLetterStart
-- name    : DynApproxIdx_Main_NativeGoodEditLetterStart
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T01:27:05.607989+00:00
-- url     : https://prove2.me/theorems/e2e16991-8f62-5dd3-93a8-4f1988a5cb93
-- title:
--   Good-live letter-edit ingress with a compatible middle-buffer choice
-- statement:
--   The five-command good-edit ingress prefix establishes the exact letter-ingress state required by the measured edit runner, while preserving the old and new window-pointer cells. Taking both window bases at the selected middle buffer makes the mode-dependent middle pointer agree with the runner's required pointer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, dynamic dictionary and local parse repair construction.

import Definitions.hex_b7.hex_a1.Def_DynApproxIdx_Main_NativeGoodEditIngressProgram
import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory

namespace DynApproxIdx.Main.NativeGoodEditLetterStart
open RangeTree.RAM NativeLetterIngress NativeGoodEditIngressProgram NativeRawBaseEdit
open NativeGoodEditIngress NativeRejectedHardQuery NativeEnterRejectedMode
open NativeStartEditDirectory DualPatchFringes

/-- The accepted good-live ingress prefix can seed the letter-level edit runner when both
window pointers are placed at its middle buffer. For insertion the old window is empty; for
deletion the new window is empty. This records the pointer compatibility that the raw fallback
setup alone does not expose. -/
def Spec : Prop :=
  ∀ (R U inv B top i : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
    (old : OrderedNameTable.Table) (T : List ℕ) (e : Edit) (s : NatState),
    GoodLive R U inv B top t L old T s →
    (e.operation i).Valid T → (e.radix B)^3 < R →
    top + NativeLetterIngress.allocated t e + NativeRawBaseReplacement.used e +
      1100 * NativeRunRejectedEdit.spliceScale T.length e.newLength ^ 2 ≤ width U →
    (∀ id < L.length + 1, top + NativeLetterIngress.allocated t e +
      NativeRawBaseReplacement.used e +
      SignatureArena.spliceWords old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤ width U) →
    let s' := s.put flagCell 1
    s'.mem 4 = e.tag → s'.mem 45 = i → e.rawInput s' →
    s.mem oldMiddle = middle U → s.mem newMiddle = middle U →
    ∃ d,
      BEval R (NativeGoodEditIngressProgram.program U inv) s 5 d ∧
      NativeRawBaseEdit.Setup R B top (NativeEnterRejectedMode.width U)
        (NativeEnterRejectedMode.middle U) (NativeEnterRejectedMode.descriptor U) inv
        (s'.mem FixedScaleController.directory) i t L e old T d ∧
      d.mem oldMiddle = middle U ∧ d.mem newMiddle = middle U ∧
      NativeStartEditDirectory.middle e (NativeEnterRejectedMode.middle U)
        (NativeEnterRejectedMode.middle U) = NativeEnterRejectedMode.middle U

end DynApproxIdx.Main.NativeGoodEditLetterStart


