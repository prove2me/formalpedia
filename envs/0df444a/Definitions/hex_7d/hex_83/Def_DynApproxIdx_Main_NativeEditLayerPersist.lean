-- Prove2me | Definitions.hex_7d.hex_83.Def_DynApproxIdx_Main_NativeEditLayerPersist
-- name    : DynApproxIdx_Main_NativeEditLayerPersist
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:28:38.789469+00:00
-- url     : https://prove2.me/theorems/7d83fd93-81a1-5a25-b7e3-522d986811f8
-- title:
--   An edit layer keeps the persistent region before its row commit
-- statement:
--   If every scratch region of an edit layer (workspace, side-cache log, emitted window sources and middle buffers) lies at or above a bound hi, and the emitted records fit below U ≤ hi ≤ 68U, then the state on which the layer's row commit runs agrees with the layer's input on every cell of the directory and record area below the old cursor and on every cell in [U, hi).
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_d7.hex_d8.Def_DynApproxIdx_Main_NativeExecuteEditLayerFramed

namespace DynApproxIdx.Main.NativeEditLayerPersist
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController
open NativePermanentSideArguments NativeExecuteEditLayer NativeFinishEditPatch

/-- If every scratch region of an edit layer (workspace, side log, emitted windows, middle
buffers) lies at or above `hi`, and the emitted records fit below `U ≤ hi`, then before its row
commit the layer has kept every cell of the directory and record area below the old cursor and
every cell in `[U, hi)`. -/
def Spec : Prop :=
  ∀ (w : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (ω : ℕ→BitVec w) (c u v : Config w)
    (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (beforeCommit : NatState) (D hi : ℕ),
    let a:=p.current
    let b:=p.relay so sn L' L''
    let trace:=visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
    Emitted p b wo wn root u v → NativeExecuteEditLayerFramed.Frame p W cache ω c u v so sn L' L'' beforeCommit →
    160 ≤ D → a.top+wo+wn ≤ a.U → a.U ≤ hi → hi ≤ 68*a.U →
    hi+3 ≤ p.oldMiddle → hi+3 ≤ p.newMiddle → hi ≤ so → hi ≤ sn →
    hi ≤ W.packets → hi ≤ W.work → hi ≤ W.journal → (∀ i∈trace.log,hi ≤ i) →
    ∀ i,D ≤ i → (i < a.top ∨ (a.U ≤ i ∧ i < hi)) → beforeCommit.mem i=(TemporarySideJournal.observe c).mem i
end DynApproxIdx.Main.NativeEditLayerPersist


