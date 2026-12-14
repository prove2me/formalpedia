-- Prove2me | Definitions.hex_5a.hex_e4.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBufferPreserved
-- name    : DynApproxIdx_Main_NativeGoodEmittedCompilerBufferPreserved
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T01:39:16.46428+00:00
-- url     : https://prove2.me/theorems/5ae40ea2-e001-57fe-a2c7-52c401b1d1ef
-- title:
--   Emitted compiler rows survive parse repair
-- statement:
--   Rows emitted by an edit for the next parse level retain their serialized compiler representation across the current level’s directory repair, provided the buffer is placed above the separated scratch region.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; physical compiler buffer frame and emitted row serialization

import Definitions.hex_dc.hex_45.Def_DynApproxIdx_Main_NativeGoodCompilerBufferPreserved
import Definitions.hex_f1.hex_f7.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBuffer

namespace DynApproxIdx.Main.NativeGoodEmittedCompilerBufferPreserved
open DynBrooks NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeReplacementTree TemporarySideJournal DirectoryParseRepair
open FixedScaleController NativeMeasuredSplice MeasuredSpliceCompanion DualPatchFringes
open RangeTree.RAM

/-- The next compiler's emitted named-row buffer remains available after the preceding
directory repair, provided it occupies the separated scratch region. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (mode : Pass) (a : Arena) (D j H top words U : ℕ)
    (row : PassRow) (x : OrderedNameTable.Table) (old done : Finset ℕ)
    (p : NativeExecuteEditLayer.Plan)
    (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol)
    (u s d : Config bits),
    let b := p.relay so sn L' L''
    Enough a → a.limit = U → a.jobs = 67*U → top+words ≤ U →
    base a.C U + 32 ≤ scratch U + 16 → (rowAddress D j)+1 < scratch U →
    scratch U ≤ b.newSrc →
    DirectoryParseRepair.Output mode a j H D top words row x old done
      (TemporarySideJournal.observe s) (TemporarySideJournal.observe d) →
    NativeExecuteEditLayer.Emitted p b wo wn root u s →
    NativeNumericFormation.wordsAt (TemporarySideJournal.observe d).mem b.newSrc
      (NativeReplacementTree.buffer p.current.widths
        (NativeReplacementTree.namedRows b.newTable b.newRows))

end DynApproxIdx.Main.NativeGoodEmittedCompilerBufferPreserved


