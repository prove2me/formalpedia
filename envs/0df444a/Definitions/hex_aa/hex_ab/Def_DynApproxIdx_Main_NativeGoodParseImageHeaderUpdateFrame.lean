-- Prove2me | Definitions.hex_aa.hex_ab.Def_DynApproxIdx_Main_NativeGoodParseImageHeaderUpdateFrame
-- name    : DynApproxIdx_Main_NativeGoodParseImageHeaderUpdateFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T16:00:46.51829+00:00
-- url     : https://prove2.me/theorems/aaabf1d9-c35a-5464-a0f8-ab65815f5f7b
-- title:
--   The parse image survives choosing a separate fallback arena size
-- statement:
--   The parser and fallback index may use different allocation sizes even though they share a header cell. Changing that cell does not affect the persistent parse directory, measured companion records, or non-letter parse invariant, provided the parse arena begins above address 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_40.hex_0a.Def_DynApproxIdx_Main_NativeGoodParseImageMemoryFrame

namespace DynApproxIdx.Main.NativeGoodParseImageHeaderUpdateFrame
open NativeGoodParseImageMemoryFrame NativeParseLevelsNoLetter NativeParseLevels
open NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow header)
open RangeTree.RAM

/-- Updating the shared arena-size header to a separately allocated fallback size leaves the
parse image intact, because the header cell is outside the directory and companion planes. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s : NatState) (x : ℕ),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    160 ≤ U →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (s.put (header + 7) x)

end DynApproxIdx.Main.NativeGoodParseImageHeaderUpdateFrame


