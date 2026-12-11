-- Prove2me | Definitions.hex_ea.hex_bf.Def_DynApproxIdx_Main_NativeParseLevelsAdvance
-- name    : DynApproxIdx_Main_NativeParseLevelsAdvance
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:10:07.091275+00:00
-- url     : https://prove2.me/theorems/eabf58b6-b99d-5207-9611-62a9574ae2ba
-- title:
--   One repaired parse layer carries the persistent parse
-- statement:
--   If the measured arenas are separated, the placed records lie above the directory, and a layer repairs the dictionary of one level with faithful contexts, then the persistent parse holds again at the advanced cursor, with the repaired row, dictionary and decoder at that level, the layer's placed records for its mode, and all other levels kept.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_95.hex_1b.Def_DynApproxIdx_Main_NativeParseLevelsKeep
import Definitions.hex_d4.hex_17.Def_DynApproxIdx_Main_NativeTreeNodesDone

namespace DynApproxIdx.Main.NativeParseLevelsAdvance
open FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable
open NativeParseLevels (Image arenaAt doneAt)
open NativeParseLevelsKeep (Separated)
open Classical

/-- The pass row written by a layer that repairs level `j` to the dictionary `x`. -/
def repairedRow (row : PassRow) (src : ℕ) (x : Table) : PassRow :=
  {source:=src,population:=(MeasuredSequence.flatten x).length,half:=row.half,side:=row.side,companion:=row.companion}

/-- One layer that repairs the dictionary of level `j` to `x`, with faithful contexts, carries the
persistent parse to the advanced cursor: level `j` holds the repaired row and dictionary with its new decoder, the
placed records of its mode are the layer's, and all other levels are kept. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
    (j words : ℕ) (x : Table) (done : Finset ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
    Image ops arenas D H top U rows xs dones decs names s → j<H → Separated ops arenas H →
    (∀ mo,highReady (minSource D H) (dones mo)) → top+words ≤ U →
    Output (NativeParseInfo.kind (ops j)) (arenaAt ops arenas j) j H D top words (rows j) x (doneAt ops dones j) done s d →
    (∀ t∈x,PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t)) →
    let dones':=Function.update dones (NativeParseInfo.kind (ops j)) done
    Image ops arenas D H (top+words) U (Function.update rows j (repairedRow (rows j) (d.mem 54) x))
      (Function.update xs j x) dones' (Function.update decs j dec) (Function.update names j name) d ∧ ∀ mo,highReady (minSource D H) (dones' mo)
end DynApproxIdx.Main.NativeParseLevelsAdvance


