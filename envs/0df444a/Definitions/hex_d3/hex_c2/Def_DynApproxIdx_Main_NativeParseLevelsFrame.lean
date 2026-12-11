-- Prove2me | Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame
-- name    : DynApproxIdx_Main_NativeParseLevelsFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:09:39.873584+00:00
-- url     : https://prove2.me/theorems/d3c22048-2bbf-5d10-b7e6-bcf3ec867b87
-- title:
--   The persistent parse depends only on its directory, records and companion records
-- statement:
--   If the placed records lie above the directory, any memory that agrees with the given one on the directory and record area below the cursor and on the companion records of both measured arenas keeps the persistent parse with the same rows, dictionaries and placed records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_95.hex_1b.Def_DynApproxIdx_Main_NativeParseLevelsKeep
import Definitions.hex_d4.hex_17.Def_DynApproxIdx_Main_NativeTreeNodesDone

namespace DynApproxIdx.Main.NativeParseLevelsFrame
open FixedScaleController DirectoryParseRepair NativeNumericFormation
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable
open NativeParseLevels (Image arenaAt doneAt)
open MeasuredSpliceCompanion (base)

/-- The persistent parse reads only the directory and record area below the cursor and the
companion records of the arenas: any memory that keeps these cells keeps the parse. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    Image ops arenas D H top U rows xs dones decs names s → (∀ mo,highReady (minSource D H) (dones mo)) →
    (∀ c,D ≤ c → c < top → d.mem c=s.mem c) →
    (∀ l<H,∀ q<(arenaAt ops arenas l).limit,∀ k<32,
      d.mem (base (arenaAt ops arenas l).C q+k)=s.mem (base (arenaAt ops arenas l).C q+k)) →
    Image ops arenas D H top U rows xs dones decs names d
end DynApproxIdx.Main.NativeParseLevelsFrame


