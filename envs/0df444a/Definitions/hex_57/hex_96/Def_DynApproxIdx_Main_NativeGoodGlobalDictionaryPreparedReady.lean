-- Prove2me | Definitions.hex_57.hex_96.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPreparedReady
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryPreparedReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T06:41:42.245035+00:00
-- url     : https://prove2.me/theorems/5796e480-d5d2-525e-aa35-27f907c80b61
-- title:
--   The global dictionary floor assembles the compiler preparation callback
-- statement:
--   If an edit plan uses the placed global name dictionary stored in its header root cell and all its reachable records satisfy the source-floor invariant, then buffer preparation preserves that invariant. Combined with ordinary old and new window readiness, this supplies the complete origin-aware callback required by the compiler schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal callback lemma for Theorem 1.1.

import Definitions.hex_3d.hex_13.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryFloor
import Definitions.hex_6b.hex_37.Def_DynApproxIdx_Main_NativeGoodPreparedReadyFromFacts
import Definitions.hex_02.hex_be.Def_DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReadyNoLetter

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryPreparedReady
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeExecuteEditLayer NativeExecutePatchPair NativePrepareEditPatchBuffers
open NativeParseLevelsCompilerScheduleReadyNoLetter NativeGoodPreparedGlobalDictionaryFloor
open NativeGoodPreparedReadyFromFacts NativeNumericFormation NativeMeasuredSplice
open OrderedNameTable DualPatchFringes SignatureArena SignatureProvenance RangeTree.RAM

/-- A compiler callback seeded with the global name dictionary gets the complete
origin-aware PreparedReady result from ordinary old/new readiness and its global
dictionary placement/floor invariant. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ : ℕ) (p : NativeExecuteEditLayer.Plan) (v : DynBrooks.Config bits),
    160 ≤ p.current.U → p.current.top ≤ p.current.U →
    p.root = (TemporarySideJournal.observe v).mem (header + 9) →
    optionPlaced p.radix (RangeTree.RAM.cap σ) p.current.top
      (TemporarySideJournal.observe v) (header + 9) p.dictionary →
    (∀ i ∈ SignatureProvenance.optional (TemporarySideJournal.observe v) (header + 9) p.dictionary,
      160 ≤ i) →
    DualPatchFringes.scratch p.current.U + 67 ≤ p.oldMiddle - 3 →
    DualPatchFringes.scratch p.current.U + 67 ≤ p.newMiddle - 3 →
    (∀ (z : DynBrooks.Config bits),
      NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
        p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
        (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) →
      NativeExecutePatchPair.Ready σ p.radix p.current.top p.root .old p.edges p.left
        p.current.widths p.current.sides p.dictionary p.vocabulary z ∧
      NativeExecutePatchPair.ReadyAfterOld σ p.radix p.current.top p.edges p.left p.right
        p.current.widths p.current.sides p.dictionary p.vocabulary z) →
    ∀ z, NativeParseLevelsCompilerScheduleReadyNoLetter.PreparedReady σ p v z

end DynApproxIdx.Main.NativeGoodGlobalDictionaryPreparedReady


