-- Prove2me | Definitions.hex_0d.hex_65.Def_DynApproxIdx_Main_NativeGoodEmptyFirstEditParseImage
-- name    : DynApproxIdx_Main_NativeGoodEmptyFirstEditParseImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T16:03:07.231327+00:00
-- url     : https://prove2.me/theorems/0d65ac68-b426-54ac-80fb-db771dc07796
-- title:
--   The first empty-text edit preserves the standard parse image for repair
-- statement:
--   For an initially empty raw fallback index, install a separately sized fallback header, seed its empty dictionary, and set its old/new window pointers. If the fallback source cursor and inverse plane lie beyond the standard parse arena, then the parse image survives the entire setup and prepared edit ingress. It is consequently available as the old image for the first parse repair.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_aa.hex_ab.Def_DynApproxIdx_Main_NativeGoodParseImageHeaderUpdateFrame
import Definitions.hex_67.hex_8f.Def_DynApproxIdx_Main_NativeGoodPreparedParseFrameStandardApplication
import Definitions.hex_dd.hex_75.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSeed
import Definitions.hex_47.hex_c8.Def_DynApproxIdx_Main_NativeGoodParseImagePointerFrame
import Definitions.hex_c6.hex_2c.Def_DynApproxIdx_Main_NativeGoodParseImageIngressFrameGeneralized

namespace DynApproxIdx.Main.NativeGoodEmptyFirstEditParseImage
open NativeGoodParseImageHeaderUpdateFrame NativeGoodParseImageMemoryFrame
open NativeGoodParseImagePointerFrame NativeGoodParseImageIngressFrameGeneralized
open NativeGoodPreparedParseFrameStandardApplication NativeParseLevelsNoLetter
open NativeParseLevelsInit NativeLetterIngress NativeStartEditDirectory
open NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow header)
open NativeEnterRejectedMode (width middle descriptor)
open DualPatchFringes (oldMiddle newMiddle)
open NativeGoodEmptyLiveSeed (seed)
open RangeTree.RAM

/-- The first insertion begins with an empty raw dictionary. Seed it above the initialized
parse image, install its shared window pointers, then frame the prepared raw edit so the
original non-letter parse image remains available as the old side of the repair. -/
def Spec : Prop :=
  ∀ (R B jobs parseU H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (D parseTop : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (initial : NatState)
    (high : ∀ mo, highReady (minSource D H) (dones mo))
    (fallbackU inv top i : ℕ) (e : Edit) (s0 raw final : NatState)
    (words : ℕ) (L' : List ParseSymbol),
    ImageWithNoLetter ops arenas D H parseTop parseU rows xs dones decs names initial →
    160 ≤ parseU →
    arenas = NativeParseLevelsInit.arenas R B jobs parseU H →
    66 * parseU + 32 ≤ top → parseU + 1 ≤ fallbackU →
    66 * parseU + 32 ≤ inv →
    0 < H →
    BEval R (NativeGoodEditIngressProgram.program fallbackU inv)
      (((seed fallbackU inv B top (initial.put (header + 7) fallbackU)).put oldMiddle
          (middle fallbackU)).put newMiddle (middle fallbackU)) 5 s0 →
    Prepared R B top (width fallbackU) (middle fallbackU) (middle fallbackU)
      (descriptor fallbackU) inv i (none : OrderedNameTable.Table) [] e [] s0 raw final words L' →
    ImageWithNoLetter ops arenas D H parseTop parseU rows xs dones decs names final

end DynApproxIdx.Main.NativeGoodEmptyFirstEditParseImage


