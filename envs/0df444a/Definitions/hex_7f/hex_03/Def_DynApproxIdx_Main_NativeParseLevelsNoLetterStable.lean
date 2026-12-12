-- Prove2me | Definitions.hex_7f.hex_03.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterStable
-- name    : DynApproxIdx_Main_NativeParseLevelsNoLetterStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T06:08:29.736316+00:00
-- url     : https://prove2.me/theorems/7f039673-ded3-5ed5-ac07-2e396b1abf62
-- title:
--   Stability of the non-letter parse image across the fixed-scale gate
-- statement:
--   The persistent hierarchy of measured parse levels, together with the invariant that its stored dictionary keys are non-letter keys, survives the stable memory frame used by the fixed-scale gate. The hierarchy is proved from its level tables, arena records, and decoder data; the non-letter condition depends only on the unchanged tables.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; persistence of the parse image across the stable gate frame.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_f7.hex_a1.Def_DynApproxIdx_Main_NativeRunEditDirectory
import Definitions.hex_7f.hex_95.Def_DynApproxIdx_Main_NativeParseLevelsScheduleStable

namespace DynApproxIdx.Main.NativeParseLevelsNoLetterStable
open DynBrooks FixedScaleController DirectoryParseRepair NativeNumericFormation
open NativeParseLevelsNoLetter NativeParseLevelsScheduleStable NativeRunEditDirectory
open RangeTree.RAM

/-- The persistent parse image, including its non-letter-key invariant, survives the stable
frame used to pass through the fixed-scale gate. -/
def Spec : Prop :=
  ∀ (w : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : Config w),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (FixedScaleController.observe s) →
    (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
    NativeRunEditDirectory.Stable s d →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (FixedScaleController.observe d)

end DynApproxIdx.Main.NativeParseLevelsNoLetterStable


