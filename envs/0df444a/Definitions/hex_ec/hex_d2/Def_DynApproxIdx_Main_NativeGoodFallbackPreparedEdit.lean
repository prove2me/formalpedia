-- Prove2me | Definitions.hex_ec.hex_d2.Def_DynApproxIdx_Main_NativeGoodFallbackPreparedEdit
-- name    : DynApproxIdx_Main_NativeGoodFallbackPreparedEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T02:47:11.432296+00:00
-- url     : https://prove2.me/theorems/ecd26f13-1496-5988-ba08-cafe0697e4c6
-- title:
--   Prepare a good edit from a fallback-backed live image
-- statement:
--   For a nonempty edit history, the stable good-mode image supplies the live text and dictionary state needed by the edit ingress. Under the edit's validity and capacity bounds, the actual handler prefix installs its middle pointers, enters the raw edit routine, and prepares the measured edit state consumed by the parse repair schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_59.hex_11.Def_DynApproxIdx_Main_NativeGoodFallbackImageLive
import Definitions.hex_59.hex_44.Def_DynApproxIdx_Main_NativeGoodEditStartPreparedWithPointerInstall

namespace DynApproxIdx.Main.NativeGoodFallbackPreparedEdit
open DynBrooks NativeFallbackImage NativeGoodFallbackImageLive NativeGoodEditIngress
open NativeLetterIngress NativeStartEditDirectory
open NativeRawBaseReplacement NativeRunRejectedEdit NativeEnterRejectedMode
open SignatureArena FixedScaleController

/-- From a nonempty stable good-mode image backed by the fallback raw text, derive the live
edit state and run pointer installation, good edit ingress, and measured preparation. -/
def Spec (sc M X E N C : ℕ) : Prop :=
  ∀ {w : ℕ} (es : List Op) (ts : List ℕ) (coins : ℕ) (c : DynBrooks.Config w),
    es ≠ [] → NativeGoodFallbackImage.image sc M X E N C es ts coins c.mem →
    ∃ (U inv B top : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
      (old : OrderedNameTable.Table),
      GoodLive (RangeTree.RAM.cap sc) U inv B top t L old ts (FixedScaleController.observe c) ∧
      ∀ (i : ℕ) (e : Edit),
        (e.operation i).Valid ts → (e.radix B)^3 < RangeTree.RAM.cap sc →
        top + allocated t e + NativeRawBaseReplacement.used e +
          1100 * NativeRunRejectedEdit.spliceScale ts.length e.newLength ^ 2 ≤ width U →
        (∀ id < L.length + 1, top + allocated t e + NativeRawBaseReplacement.used e +
          SignatureArena.spliceWords old (NativeRawBaseEditMeaning.replacement e id) i e.oldLength ≤ width U) →
        ((FixedScaleController.observe c).put NativeRejectedHardQuery.flagCell 1).mem 4 = e.tag →
        ((FixedScaleController.observe c).put NativeRejectedHardQuery.flagCell 1).mem 45 = i →
        e.rawInput ((FixedScaleController.observe c).put NativeRejectedHardQuery.flagCell 1) →
        ∃ (cost words : ℕ) (s₀ u d : RangeTree.RAM.NatState) (L' : List ParseSymbol),
          cost ≤ NativeLetterIngress.duration t (old.map SignatureArena.encode) e + 5 ∧
          words ≤ NativeLetterIngress.allocated t e ∧
          RangeTree.RAM.BEval (RangeTree.RAM.cap sc)
            (NativeGoodEditStartPreparedWithPointerInstall.program U inv)
            (FixedScaleController.observe c) (7+cost) d ∧
          NativeStartEditDirectory.Prepared (RangeTree.RAM.cap sc) B top (width U)
            (NativeEnterRejectedMode.middle U) (NativeEnterRejectedMode.middle U)
            (NativeEnterRejectedMode.descriptor U) inv i t L e ts s₀ u d words L'

end DynApproxIdx.Main.NativeGoodFallbackPreparedEdit


