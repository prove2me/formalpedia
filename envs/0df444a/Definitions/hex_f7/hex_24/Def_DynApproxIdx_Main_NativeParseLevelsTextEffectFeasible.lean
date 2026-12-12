-- Prove2me | Definitions.hex_f7.hex_24.Def_DynApproxIdx_Main_NativeParseLevelsTextEffectFeasible
-- name    : DynApproxIdx_Main_NativeParseLevelsTextEffectFeasible
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T04:05:13.956964+00:00
-- url     : https://prove2.me/theorems/f7241d41-6dc1-5a86-8844-17851a5cba6e
-- title:
--   Advance a sound parse image under a feasible actual runner layout
-- statement:
--   If the physical parse image and an aligned parse-level patch are present, and each actual origin-aware runner witness satisfies the layout bounds for its own word count and relay positions, then the runner advances a sound parse image and the selected measured tree spells the edited text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_fb.hex_f5.Def_DynApproxIdx_Main_NativeParseLevelsEffect
import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance
import Definitions.hex_27.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsTextLift
import Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin

namespace DynApproxIdx.Main.NativeParseLevelsTextEffectFeasible
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativePermanentSideArguments NativeExecuteEditLayer NativeExecuteEditLayerFramed
open NativeParseLevels NativeParseLevelsSoundAdvance NativeParseLevelsEffect
open NativeParseLevelsSoundAdvance NativeParseLevelsTextLift NativeParseInfo NativeNumericFormation
open NativeRunEditDirectory NativeRunEditDirectoryOrigin NativeEditDirectoryStepOrigin
open NativeEditLayerMeaning
open NativeParseLevelsKeep (Separated)
open NativeLazyParseSide (Cache)
open LocalParseSplice (applies)
open NativeMeasuredSplice OrderedNameTable MeasuredParseEndpoints MeasuredSequence NativeAllQuerySides
open Classical

/-- The parse layout facts for one particular execution of the directory runner. -/
def LayoutAt {w : ℕ} (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (c : Config w) (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ) : Prop :=
  let bodyIn := run K.P K.ω c scan
  let a := p.current
  let e := p.update wo wn
  let b := p.relay so sn L' L''
  let trace := visit W.planes NativePermanentSidePackets.emptyCache K.ω
    (b.oldIDs ++ b.newIDs) cache bodyIn.coinPos
  (∀ mo, highReady (minSource D H) (dones mo)) ∧ Separated ops arenas H ∧ j < H ∧
  a.mode = NativeParseInfo.kind (ops j) ∧ a.arena = arenaAt ops arenas j ∧ a.pass = j ∧
  a.layers = H ∧ a.table = D ∧ a.row = rows j ∧ a.old = doneAt ops dones j ∧ a.U = U ∧
  a.top + wo + wn + words ≤ U ∧ U ≤ hi ∧ hi ≤ 68*U ∧
  (∀ l < H, MeasuredSpliceCompanion.base (arenaAt ops arenas l).C
    (arenaAt ops arenas l).limit ≤ hi) ∧
  hi+3 ≤ p.oldMiddle ∧ hi+3 ≤ p.newMiddle ∧ hi ≤ so ∧ hi ≤ sn ∧
  hi ≤ W.packets ∧ hi ≤ W.work ∧ hi ≤ W.journal ∧ (∀ i ∈ trace.log, hi ≤ i) ∧
  (∀ t ∈ e.result, PreparedParseContexts.faithful (ops j) dec name
    (SignatureArena.encode t))

/-- Every actual effect witness has layout only at its own bounded word count and relay sizes. -/
def FitsEffect {w : ℕ} (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (c : Config w) (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ) : Prop :=
  ∀ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    scan ≤ NativeSelectEditPass.budget ∧
    (run K.P K.ω c scan).coinPos = c.coinPos ∧
    (∀ i, 128 ≤ i → (run K.P K.ω c scan).mem i = c.mem i) ∧
    Outcome N (NativeEditDirectoryStep.bodyAt K.pc p.op) p W cache K.P K.ω
      (run K.P K.ω c scan) execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    Frame p W cache K.ω (run K.P K.ω c scan) u v so sn L' L'' beforeCommit ∧
    NativeExecuteEditLayerOrigin.PublishedDictionary K.σ p wo wn root u v →
    LayoutAt K N p W cache c ops arenas D H U rows xs dones decs names j hi dec name scan execution
      wo wn words root so sn L' L'' u v start beforeCommit commitOut done

/-- A real runner witness with feasible layout advances both sound parse memory and its
represented token text. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (c d : Config w) (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (edit : LocalParseSplice.Patch) (before after : List ParseSymbol),
    ImageWithSound ops arenas D H p.current.top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    j < H → p.op = ops j → p.current.original = xs j → p.decode = decs j →
    Aligned p edit → applies edit before after →
    flatten (asMeasured p p.current.original) = before →
    FitsEffect K N p W cache c ops arenas D H U rows xs dones decs names j hi dec name →
    NativeRunEditDirectoryOrigin.Effect K N p W cache c d →
    ∃ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol)
      (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
      scan ≤ NativeSelectEditPass.budget ∧
      Outcome N (NativeEditDirectoryStep.bodyAt K.pc p.op) p W cache K.P K.ω
        (run K.P K.ω c scan) execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
      Frame p W cache K.ω (run K.P K.ω c scan) u v so sn L' L'' beforeCommit ∧
      ImageWithSound ops arenas D H (p.current.top+wo+wn+words) U
        (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (commitOut.mem 54)
          (p.update wo wn).result))
        (Function.update xs j (p.update wo wn).result)
        (Function.update dones (NativeParseInfo.kind (ops j)) done)
        (Function.update decs j dec) (Function.update names j name)
        (TemporarySideJournal.observe d) ∧
      (∀ mo, highReady (minSource D H)
        (Function.update dones (NativeParseInfo.kind (ops j)) done mo)) ∧
      flatten (asMeasured p (p.update wo wn).result) = after

end DynApproxIdx.Main.NativeParseLevelsTextEffectFeasible


