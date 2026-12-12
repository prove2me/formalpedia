-- Prove2me | Definitions.hex_47.hex_c8.Def_DynApproxIdx_Main_NativeGoodParseImagePointerFrame
-- name    : DynApproxIdx_Main_NativeGoodParseImagePointerFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:19:09.243949+00:00
-- url     : https://prove2.me/theorems/47c8737c-7150-5df7-be30-b72153d725e6
-- title:
--   The persistent parse image survives patch-window pointer stores
-- statement:
--   The old and new patch-window pointers occupy cells 149 and 150. A standard parse image stores its directory from address 160 onward and its companion records at or above the arena limit. When that limit is at least 160, installing the pointers preserves all parse-image memory and hence the non-letter parse invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_40.hex_0a.Def_DynApproxIdx_Main_NativeGoodParseImageMemoryFrame

namespace DynApproxIdx.Main.NativeGoodParseImagePointerFrame
open NativeGoodParseImageMemoryFrame NativeParseLevelsNoLetter NativeParseLevels
open NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open DualPatchFringes (oldMiddle newMiddle)
open RangeTree.RAM

/-- Installing the old/new patch-window pointers at cells 149 and 150 leaves the persistent
parse image intact, since its directory and companion records start at or above 160. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    160 ≤ U →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    (∀ j, j ≠ oldMiddle → j ≠ newMiddle → d.mem j = s.mem j) →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodParseImagePointerFrame


