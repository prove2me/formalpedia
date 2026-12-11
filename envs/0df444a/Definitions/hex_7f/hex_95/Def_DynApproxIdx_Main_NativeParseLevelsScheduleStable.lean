-- Prove2me | Definitions.hex_7f.hex_95.Def_DynApproxIdx_Main_NativeParseLevelsScheduleStable
-- name    : DynApproxIdx_Main_NativeParseLevelsScheduleStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T13:23:19.280186+00:00
-- url     : https://prove2.me/theorems/7f95fa19-a1d9-58e0-874b-fc8406db41f4
-- title:
--   Persistent parse image under stable edit frames
-- statement:
--   A persistent parse image is unchanged by a native edit runner's stable final frame. The image is stated on the natural-number observation of the runtime configuration; the stable frame preserves every memory cell used by the directory and companion parse records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; persistence of the parse image under the stable memory frame.

import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame
import Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin

namespace DynApproxIdx.Main.NativeParseLevelsScheduleStable
open DynBrooks FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation NativeRunBoundaries
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable MeasuredParseEndpoints
open DualPatchFringes
open NativeParseLevels NativeParseLevelsFrame NativeRunEditDirectory NativeRunEditDirectoryOrigin
open MeasuredSpliceCompanion (base)

/-- The persistent parse image survives the edit directory's stable final frame. -/
def Spec : Prop :=
  ∀ (w : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : Config w),
    Image ops arenas D H top U rows xs dones decs names (SignatureArena.observe s) →
    (∀ mo,highReady (minSource D H) (dones mo)) →
    Stable s d → Image ops arenas D H top U rows xs dones decs names (SignatureArena.observe d)
end DynApproxIdx.Main.NativeParseLevelsScheduleStable


