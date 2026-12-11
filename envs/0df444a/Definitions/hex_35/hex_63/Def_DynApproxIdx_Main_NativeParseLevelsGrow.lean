-- Prove2me | Definitions.hex_35.hex_63.Def_DynApproxIdx_Main_NativeParseLevelsGrow
-- name    : DynApproxIdx_Main_NativeParseLevelsGrow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:18:20.097976+00:00
-- url     : https://prove2.me/theorems/35633862-34c8-5263-bebc-644818d97223
-- title:
--   The persistent parse survives advancing the cursor
-- statement:
--   If the placed records lie above the directory, the persistent parse holds at any larger cursor within the record area for any memory that agrees on the directory and record area below the old cursor and on the companion records of both arenas.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_95.hex_1b.Def_DynApproxIdx_Main_NativeParseLevelsKeep
import Definitions.hex_d4.hex_17.Def_DynApproxIdx_Main_NativeTreeNodesDone

namespace DynApproxIdx.Main.NativeParseLevelsGrow
open FixedScaleController DirectoryParseRepair NativeNumericFormation
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable
open NativeParseLevels (Image arenaAt doneAt)
open MeasuredSpliceCompanion (base)

/-- The persistent parse survives advancing the cursor. It reads only the directory and record area below the cursor and the
companion records of the arenas: any memory that keeps these cells keeps the parse. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : NatState),
    ∀ top' : ℕ,Image ops arenas D H top U rows xs dones decs names s → (∀ mo,highReady (minSource D H) (dones mo)) →
    top ≤ top' → top' ≤ U →
    (∀ c,D ≤ c → c < top → d.mem c=s.mem c) →
    (∀ l<H,∀ q<(arenaAt ops arenas l).limit,∀ k<32,
      d.mem (base (arenaAt ops arenas l).C q+k)=s.mem (base (arenaAt ops arenas l).C q+k)) →
    Image ops arenas D H top' U rows xs dones decs names d
end DynApproxIdx.Main.NativeParseLevelsGrow


