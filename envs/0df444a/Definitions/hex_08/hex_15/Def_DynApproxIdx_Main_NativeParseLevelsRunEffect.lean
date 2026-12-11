-- Prove2me | Definitions.hex_08.hex_15.Def_DynApproxIdx_Main_NativeParseLevelsRunEffect
-- name    : DynApproxIdx_Main_NativeParseLevelsRunEffect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T13:40:41.45923+00:00
-- url     : https://prove2.me/theorems/08156976-e9b2-5a20-a513-9617adc142e7
-- title:
--   Parse image through the directory runner effect
-- statement:
--   For the actual pass effect of the provenance-carrying directory runner, a per-pass layout certificate implies that the persistent parse image advances through the selected scan, the framed edit layer, and its committed output. The resulting image records the repaired level, extended vocabulary, updated directory row, and updated readiness sets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; composition of the native directory runner effect with the parse-image layer bridge.

import Definitions.hex_fb.hex_f5.Def_DynApproxIdx_Main_NativeParseLevelsEffect
import Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin

namespace DynApproxIdx.Main.NativeParseLevelsRunEffect
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair
open NativePermanentSideArguments NativeExecuteEditLayer NativeExecuteEditLayerFramed NativeEditLayerBridge NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open NativeParseLevels (Image arenaAt doneAt)
open NativeParseLevelsKeep (Separated)
open NativeRunEditDirectory (Context)
open NativeRunEditDirectoryOrigin (Effect)
open MeasuredSpliceCompanion (base)
open Classical

/-- The permanent and transient layout facts that let an aligned pass plan satisfy the
one-layer parse bridge. -/
def Layout {w : ℕ} (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (c : Config w)
    (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) : Prop :=
  ∀ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    let bodyIn:=run K.P K.ω c scan
    let a:=p.current
    let e:=p.update wo wn
    let b:=p.relay so sn L' L''
    let trace:=visit W.planes NativePermanentSidePackets.emptyCache K.ω (b.oldIDs++b.newIDs) cache bodyIn.coinPos
    (∀ mo,highReady (minSource D H) (dones mo)) ∧ Separated ops arenas H ∧ j<H ∧
    a.mode=NativeParseInfo.kind (ops j) ∧ a.arena=arenaAt ops arenas j ∧ a.pass=j ∧
    a.layers=H ∧ a.table=D ∧ a.row=rows j ∧ a.old=doneAt ops dones j ∧ a.U=U ∧
    a.top+wo+wn+words ≤ U ∧ U ≤ hi ∧ hi ≤ 68*U ∧
    (∀ l<H,base (arenaAt ops arenas l).C (arenaAt ops arenas l).limit ≤ hi) ∧
    hi+3 ≤ p.oldMiddle ∧ hi+3 ≤ p.newMiddle ∧ hi ≤ so ∧ hi ≤ sn ∧
    hi ≤ W.packets ∧ hi ≤ W.work ∧ hi ≤ W.journal ∧ (∀ i∈trace.log,hi ≤ i) ∧
    (∀ t∈e.result,PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t))

/-- The directory runner's actual pass effect advances the parse image to the committed layer
state whenever the pass has the layout obligations of `NativeEditLayerBridge`. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (c d : Config w) (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
    Image ops arenas D H p.current.top U rows xs dones decs names (TemporarySideJournal.observe c) →
    Layout K N p W cache c ops arenas D H U rows xs dones decs names j hi dec name →
    NativeRunEditDirectoryOrigin.Effect K N p W cache c d →
    ∃ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol)
      (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
      scan ≤ NativeSelectEditPass.budget ∧
      Outcome N (NativeEditDirectoryStep.bodyAt K.pc p.op) p W cache K.P K.ω
        (run K.P K.ω c scan) execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
      Frame p W cache K.ω (run K.P K.ω c scan) u v so sn L' L'' beforeCommit ∧
      Image ops arenas D H (p.current.top+wo+wn+words) U
        (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (commitOut.mem 54) (p.update wo wn).result))
        (Function.update xs j (p.update wo wn).result)
        (Function.update dones (NativeParseInfo.kind (ops j)) done)
        (Function.update decs j dec) (Function.update names j name)
        (TemporarySideJournal.observe d) ∧
      ∀ mo,highReady (minSource D H) (Function.update dones (NativeParseInfo.kind (ops j)) done mo)
end DynApproxIdx.Main.NativeParseLevelsRunEffect


