-- Prove2me | Definitions.hex_40.hex_0a.Def_DynApproxIdx_Main_NativeGoodParseImageMemoryFrame
-- name    : DynApproxIdx_Main_NativeGoodParseImageMemoryFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T15:17:04.739601+00:00
-- url     : https://prove2.me/theorems/400acaf8-8411-5358-8c63-8c076830a216
-- title:
--   The non-letter parse image survives updates outside its physical frame
-- statement:
--   The persistent parse image depends on its directory, measured record arena, and companion records. If a memory update preserves the directory cells below the source cursor and every companion record, it also preserves the image, including soundness and the no-letter condition.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame

namespace DynApproxIdx.Main.NativeGoodParseImageMemoryFrame
open NativeParseLevelsNoLetter NativeParseLevelsFrame NativeParseLevels
open NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open RangeTree.RAM

/-- A non-letter parse image survives any memory update that preserves its directory and
measured companion records. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    (∀ c, D ≤ c → c < top → d.mem c = s.mem c) →
    (∀ l, l < H → ∀ q, q < (arenaAt ops arenas l).limit → ∀ k, k < 32 →
      d.mem (base (arenaAt ops arenas l).C q + k) =
        s.mem (base (arenaAt ops arenas l).C q + k)) →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodParseImageMemoryFrame


