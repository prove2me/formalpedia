-- Prove2me | Definitions.hex_89.hex_8a.Def_DynApproxIdx_Main_NativeGoodFirstEditStandardParseImage
-- name    : DynApproxIdx_Main_NativeGoodFirstEditStandardParseImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:41:55.727326+00:00
-- url     : https://prove2.me/theorems/898a7ca2-1cbd-5bf3-8819-6bb2a03f0bf6
-- title:
--   The initialized standard parse image survives the first edit ingress
-- statement:
--   Starting from a standard initialized parse image, the five scalar good-edit setup writes and a prepared raw edit preserve the image when the arena source cursor is separated from the edit allocations. This composes the setup-frame and standard prepared-frame results.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_38.hex_30.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrame
import Definitions.hex_67.hex_8f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandardApplication

namespace DynApproxIdx.Main.NativeGoodFirstEditStandardParseImage
open NativeGoodParseImageIngressFrame NativeGoodPreparedParseFrameStandardApplication
open NativeParseLevelsNoLetter NativeParseLevelsInit NativeLetterIngress NativeStartEditDirectory
open DirectoryParseRepair NativeNumericFormation
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- Carry an initialized standard parse image across good-edit setup and the prepared raw edit,
under the source-cursor separation used by the standard arena layout. -/
def Spec : Prop :=
  ∀ (R inv B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (D parseTop : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (initial setup raw final : NatState)
    (high : ∀ mo, highReady (minSource D H) (dones mo))
    (top fwU wb bo bn row rb i : ℕ) (t : OrderedNameTable.Table)
    (L L' : List ParseSymbol) (e : Edit) (T : List ℕ) (words : ℕ),
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names initial →
    160 ≤ U →
    BEval R (NativeGoodEditIngressProgram.program U inv) initial 5 setup →
    Prepared R B top wb bo bn row rb i t L e T setup raw final words L' →
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    0 < H → 66 * U + 32 ≤ top → U + 1 ≤ fwU → 66 * U + 32 ≤ rb →
    wb = NativeEnterRejectedMode.width fwU →
    bo = NativeEnterRejectedMode.middle fwU →
    bn = NativeEnterRejectedMode.middle fwU →
    row = NativeEnterRejectedMode.descriptor fwU →
    ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names final

end DynApproxIdx.Main.NativeGoodFirstEditStandardParseImage


