-- Prove2me | Definitions.hex_d6.hex_2a.Def_DynApproxIdx_Main_NativeEditLayerBridge
-- name    : DynApproxIdx_Main_NativeEditLayerBridge
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:30:56.483743+00:00
-- url     : https://prove2.me/theorems/d62ab25f-6142-55be-a949-bb91b1354e58
-- title:
--   One executed edit layer carries the persistent parse
-- statement:
--   If the plan of an executed edit layer describes level j of the persistent parse, its scratch regions lie at or above a bound hi above both companion planes, the cursor stays below U, and the repaired dictionary has faithful parse contexts, then after the layer the persistent parse holds with level j repaired, its decoder updated, the placed records of its mode replaced and the cursor advanced by the emitted and committed words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_7d.hex_83.Def_DynApproxIdx_Main_NativeEditLayerPersist
import Definitions.hex_ea.hex_bf.Def_DynApproxIdx_Main_NativeParseLevelsAdvance
import Definitions.hex_35.hex_63.Def_DynApproxIdx_Main_NativeParseLevelsGrow
import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame

namespace DynApproxIdx.Main.NativeEditLayerBridge
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair
open NativePermanentSideArguments NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open NativeParseLevels (Image arenaAt doneAt)
open NativeParseLevelsKeep (Separated)
open MeasuredSpliceCompanion (base)
open Classical

/-- One executed edit layer at level `j` carries the persistent parse from its input to its
output: if the layer's plan describes level `j` of the parse, its scratch regions lie at or above
`hi`, the companion planes lie in `[U, hi)`, the cursor stays below `U`, and the repaired
dictionary has faithful contexts, then the parse holds after the layer with level `j` repaired
and the cursor advanced by the emitted and committed words. -/
def Spec : Prop :=
  ∀ (w N pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w)
    (cost wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState)
    (done : Finset ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (j hi : ℕ)
    (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
    let a:=p.current
    let e:=p.update wo wn
    let b:=p.relay so sn L' L''
    let trace:=visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
    let d:=run P ω c cost
    Outcome N pc p W cache P ω c cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done →
    NativeExecuteEditLayerFramed.Frame p W cache ω c u v so sn L' L'' beforeCommit →
    Image ops arenas D H a.top U rows xs dones decs names (TemporarySideJournal.observe c) →
    (∀ mo,highReady (minSource D H) (dones mo)) → Separated ops arenas H → j<H →
    a.mode=NativeParseInfo.kind (ops j) → a.arena=arenaAt ops arenas j → a.pass=j → a.layers=H → a.table=D →
    a.row=rows j → a.old=doneAt ops dones j → a.U=U →
    a.top+wo+wn+words ≤ U → U ≤ hi → hi ≤ 68*U → (∀ l<H,base (arenaAt ops arenas l).C (arenaAt ops arenas l).limit ≤ hi) →
    hi+3 ≤ p.oldMiddle → hi+3 ≤ p.newMiddle → hi ≤ so → hi ≤ sn →
    hi ≤ W.packets → hi ≤ W.work → hi ≤ W.journal → (∀ i∈trace.log,hi ≤ i) →
    (∀ t∈e.result,PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t)) →
    Image ops arenas D H (a.top+wo+wn+words) U (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (commitOut.mem 54) e.result))
      (Function.update xs j e.result) (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name) (TemporarySideJournal.observe d) ∧
    ∀ mo,highReady (minSource D H) (Function.update dones (NativeParseInfo.kind (ops j)) done mo)
end DynApproxIdx.Main.NativeEditLayerBridge


