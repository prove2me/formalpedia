-- Prove2me | Definitions.hex_67.hex_8f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandardApplication
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseFrameStandardApplication
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T13:49:33.828066+00:00
-- url     : https://prove2.me/theorems/678fe447-7334-58f5-a239-61ed70da600d
-- title:
--   Standard parse images survive a physically separated prepared edit
-- statement:
--   For a nonempty standard run/pair parse image, suppose the fallback dictionary, width plane, and inverse region begin above the standard companion plane, and the fallback allocation is large enough to keep the middle edit buffers above parser scratch. Then a prepared edit preserves the parse image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_a6.hex_75.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandard
import Definitions.hex_86.hex_9f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameImageFacts

namespace DynApproxIdx.Main.NativeGoodPreparedParseFrameStandardApplication
open NativeGoodPreparedParseFrame NativeGoodPreparedParseFrameStandard
open NativeGoodPreparedParseFrameImageFacts NativeParseLevelsNoLetter
open NativeLetterIngress NativeStartEditDirectory NativeMeasuredSplice
open NativeNumericFormation NativeEnterRejectedMode
open RangeTree.RAM

/-- A standard parse image is preserved by a prepared edit once the fallback dictionary and
inverse regions begin above the standard companion plane. -/
def Spec : Prop :=
  ∀ (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (D parseTop : ℕ)
    (rows : ℕ → FixedScaleController.PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d0 d : NatState)
    (high : ∀ mo, DirectoryParseRepair.highReady
      (DirectoryParseRepair.minSource D H) (dones mo))
    (top fwU wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L L' : List ParseSymbol) (e : Edit) (T : List ℕ) (words : ℕ),
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names s →
    0 < H →
    NativeStartEditDirectory.Prepared R B top wb bo bn row rb i t L e T s d0 d words L' →
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    160 ≤ U → 66 * U + 32 ≤ top → U + 1 ≤ fwU → 66 * U + 32 ≤ rb →
    wb = NativeEnterRejectedMode.width fwU →
    bo = NativeEnterRejectedMode.middle fwU →
    bn = NativeEnterRejectedMode.middle fwU →
    row = NativeEnterRejectedMode.descriptor fwU →
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodPreparedParseFrameStandardApplication


