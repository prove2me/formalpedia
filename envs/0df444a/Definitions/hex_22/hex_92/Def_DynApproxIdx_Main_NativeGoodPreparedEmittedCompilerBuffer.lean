-- Prove2me | Definitions.hex_22.hex_92.Def_DynApproxIdx_Main_NativeGoodPreparedEmittedCompilerBuffer
-- name    : DynApproxIdx_Main_NativeGoodPreparedEmittedCompilerBuffer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T01:53:44.017555+00:00
-- url     : https://prove2.me/theorems/2292d372-90da-52ba-b4f0-b86f1b85134a
-- title:
--   Prepared source guarantees compiler-buffer separation
-- statement:
--   The prepared edit allocates its emitted replacement rows above the parse-repair scratch region. Consequently, the current directory update preserves the serialized rows needed by the next compiler level.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; prepared edit source floor and physical compiler buffer preservation

import Definitions.hex_5a.hex_e4.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBufferPreserved
import Definitions.hex_0d.hex_8c.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloor

namespace DynApproxIdx.Main.NativeGoodPreparedEmittedCompilerBuffer
open DynBrooks NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeReplacementTree TemporarySideJournal DirectoryParseRepair
open FixedScaleController NativeMeasuredSplice MeasuredSpliceCompanion DualPatchFringes
open NativeGoodPreparedNewSourceFloor RangeTree.RAM

/-- The prepared edit source floor supplies the separation needed to preserve the concrete
emitted replacement buffer across directory repair. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (mode : Pass) (a : Arena) (D j H top words U fallbackU : ℕ)
    (lower : NativeRunBoundaries.Edge)
    (row : PassRow) (x : OrderedNameTable.Table) (old done : Finset ℕ)
    (p : NativeExecuteEditLayer.Plan)
    (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol)
    (u s d : Config bits),
    let b := p.relay so sn L' L''
    Enough a → a.limit = U → a.jobs = 67*U → top+words ≤ U →
    base a.C U + 32 ≤ scratch U + 16 → (rowAddress D j)+1 < scratch U →
    U+1 ≤ fallbackU → 2 ≤ U → lower.toList.length ≤ 1 →
    b.newSrc = sourceBase fallbackU lower →
    DirectoryParseRepair.Output mode a j H D top words row x old done
      (TemporarySideJournal.observe s) (TemporarySideJournal.observe d) →
    NativeExecuteEditLayer.Emitted p b wo wn root u s →
    NativeNumericFormation.wordsAt (TemporarySideJournal.observe d).mem b.newSrc
      (NativeReplacementTree.buffer p.current.widths
        (NativeReplacementTree.namedRows b.newTable b.newRows))

end DynApproxIdx.Main.NativeGoodPreparedEmittedCompilerBuffer


