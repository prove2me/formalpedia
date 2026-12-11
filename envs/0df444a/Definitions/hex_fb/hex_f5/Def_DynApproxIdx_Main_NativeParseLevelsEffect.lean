-- Prove2me | Definitions.hex_fb.hex_f5.Def_DynApproxIdx_Main_NativeParseLevelsEffect
-- name    : DynApproxIdx_Main_NativeParseLevelsEffect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T13:30:44.498926+00:00
-- url     : https://prove2.me/theorems/fbf55c3f-e80f-58b0-adc9-92ab8c704f0b
-- title:
--   Parse image across a selected edit layer
-- statement:
--   A bounded selection scan preserves the persistent parse image because it leaves every cell at address 128 or above unchanged. The accepted edit-layer bridge then carries that image through the committed row update, provided the actual layer has the parse-level alignment, space layout, side trace and faithful result required by the bridge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; composition of the native selection frame with the one-layer parse bridge.

import Definitions.hex_d6.hex_2a.Def_DynApproxIdx_Main_NativeEditLayerBridge

namespace DynApproxIdx.Main.NativeParseLevelsEffect
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair
open NativePermanentSideArguments NativeExecuteEditLayer NativeExecuteEditLayerFramed NativeEditLayerBridge NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open NativeParseLevels (Image arenaAt doneAt)
open NativeParseLevelsKeep (Separated)
open MeasuredSpliceCompanion (base)
open Classical

/-- The selected edit layer preserves the parse image from the state before its bounded
selection scan through the committed output. The scan's stable memory frame transports the
input image to the layer, and `NativeEditLayerBridge` carries it across the layer. -/
def Spec : Prop :=
  ∀ (w N pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (P : Program) (ω : ℕ→BitVec w)
    (c bodyIn : Config w) (cost wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ)
    (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (j hi : ℕ)
    (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
    let a:=p.current
    let e:=p.update wo wn
    let b:=p.relay so sn L' L''
    let trace:=visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache bodyIn.coinPos
    Image ops arenas D H a.top U rows xs dones decs names (TemporarySideJournal.observe c) →
    (∀ i,128 ≤ i → bodyIn.mem i=c.mem i) →
    (∀ mo,highReady (minSource D H) (dones mo)) → Separated ops arenas H → j<H →
    a.mode=NativeParseInfo.kind (ops j) → a.arena=arenaAt ops arenas j → a.pass=j →
    a.layers=H → a.table=D → a.row=rows j → a.old=doneAt ops dones j → a.U=U →
    a.top+wo+wn+words ≤ U → U ≤ hi → hi ≤ 68*U →
    (∀ l<H,base (arenaAt ops arenas l).C (arenaAt ops arenas l).limit ≤ hi) →
    hi+3 ≤ p.oldMiddle → hi+3 ≤ p.newMiddle → hi ≤ so → hi ≤ sn →
    hi ≤ W.packets → hi ≤ W.work → hi ≤ W.journal → (∀ i∈trace.log,hi ≤ i) →
    Outcome N pc p W cache P ω bodyIn cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done →
    Frame p W cache ω bodyIn u v so sn L' L'' beforeCommit →
    (∀ t∈e.result,PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t)) →
    Image ops arenas D H (a.top+wo+wn+words) U
      (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (commitOut.mem 54) e.result))
      (Function.update xs j e.result)
      (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name)
      (TemporarySideJournal.observe (run P ω bodyIn cost)) ∧
    ∀ mo,highReady (minSource D H)
      (Function.update dones (NativeParseInfo.kind (ops j)) done mo)
end DynApproxIdx.Main.NativeParseLevelsEffect


