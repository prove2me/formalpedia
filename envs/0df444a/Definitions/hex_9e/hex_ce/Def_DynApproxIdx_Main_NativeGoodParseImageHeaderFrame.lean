-- Prove2me | Definitions.hex_9e.hex_ce.Def_DynApproxIdx_Main_NativeGoodParseImageHeaderFrame
-- name    : DynApproxIdx_Main_NativeGoodParseImageHeaderFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:15:18.683187+00:00
-- url     : https://prove2.me/theorems/9ece1320-636b-5a7e-837a-638891c61b6f
-- title:
--   The persistent parse image survives a temporary size-header switch
-- statement:
--   The persistent parse hierarchy is stored in the directory, record area, and companion planes. Replacing the temporary arena-size header at its control cell leaves these physical regions unchanged and therefore preserves the full non-letter parse image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame

namespace DynApproxIdx.Main.NativeGoodParseImageHeaderFrame
open NativeParseLevelsNoLetter NativeParseLevelsFrame NativeParseLevels
open NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (header PassRow)
open RangeTree.RAM

/-- Changing the temporary arena-size header does not touch the persistent parse directory,
record areas, or companion planes. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s : NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    160 ≤ U →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (s.put (header + 7) U)

end DynApproxIdx.Main.NativeGoodParseImageHeaderFrame


