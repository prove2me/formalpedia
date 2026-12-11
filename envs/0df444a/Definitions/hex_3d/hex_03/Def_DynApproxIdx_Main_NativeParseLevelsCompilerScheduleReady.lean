-- Prove2me | Definitions.hex_3d.hex_03.Def_DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReady
-- name    : DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T21:26:14.636303+00:00
-- url     : https://prove2.me/theorems/3d0398d1-8fd2-5a80-b543-622baf96f3f8
-- title:
--   An origin-aware schedule precondition for one image-aligned compiled edit
-- statement:
--   Combine parse-image compiler-input assembly, aligned plan seeding, and stable-scan provenance transport. For a compiled edit with the replacement fringes and execution callbacks, construct an aligned plan satisfying the origin-aware per-layer schedule precondition.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_3b.hex_a7.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanOriginReady
import Definitions.hex_c9.hex_6b.Def_DynApproxIdx_Main_NativeEditLayerOriginReadyStable

namespace DynApproxIdx.Main.NativeParseLevelsCompilerScheduleReady
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput NativeParseLevelsPlanSeed
open NativeEditDirectoryStep NativeExecuteEditLayer NativeExecuteEditLayerOrigin
open NativeFinishEditPatch NativeNumericFormation NativeAdvanceEditPatchHeader DualPatchFringes
open NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin
open NativeEditLayerOriginReadyStable NativePermanentSideArguments NativeLazyParseSide
open RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints SignatureProvenance SignatureArena

/-- Readiness after buffer preparation: ordinary patch checks, provenance-aware checks, and
the old-dictionary source floor are all available from every stable scan state. -/
def PreparedReady (σ : ℕ) {bits : ℕ} (p : NativeExecuteEditLayer.Plan)
    (u z : DynBrooks.Config bits) : Prop :=
  NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
    p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
    (TemporarySideJournal.observe u) (TemporarySideJournal.observe z) →
  NativeExecutePatchPair.Ready σ p.radix p.current.top p.root .old p.edges p.left
    p.current.widths p.current.sides p.dictionary p.vocabulary z ∧
  NativeExecutePatchPair.ReadyAfterOld σ p.radix p.current.top p.edges p.left p.right
    p.current.widths p.current.sides p.dictionary p.vocabulary z ∧
  NativeExecutePatchPairOrigin.ReadyAfterOld σ p.radix p.current.top p.root p.edges p.left p.right
    p.current.widths p.current.sides p.dictionary p.vocabulary z ∧
  ∀i∈SignatureProvenance.optional ((SignatureArena.observe z).put 50 p.root) 50 p.dictionary,160 ≤ i

/-- Assemble one compiler-seeded plan directly into the origin-aware per-level schedule input.
The transient compiled edit and side-cache callbacks are explicit inputs; all stable-scan and
bank-frame transports are discharged by the accepted constructors. -/
def Spec : Prop :=
  ∀ {w : ℕ} (σ N base : ℕ) (W : Workspace) (cache : Cache) (ω : ℕ → BitVec w)
    (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j : ℕ) (op : FragmentPass) (a : Arena) (q bitBase : ℕ) (row : PassRow)
    (x : OrderedNameTable.Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (c : DynBrooks.Config w)
    (radix root bank : ℕ) (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (oldMiddle newMiddle : ℕ) (before after : List ℕ)
    (beforeTokens afterTokens : MeasuredParseEndpoints.Tokens)
    (dictionary : OrderedNameTable.Table) (vocabulary : List ParseSymbol) (edit : LocalParseSplice.Patch)
    (u : DynBrooks.Config w),
    NativeParseLevelsSoundAdvance.ImageWithSound ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j → decode = decs j →
    DirectoryParseRepair.before j H D top U i n q rs.length row
      (TemporarySideJournal.observe c).mem →
    DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) old →
    a.jobs = 67*U → bitBase = DirectoryParseRepair.sideBase U H row →
    NativeCompiledParseEdit.Input (NativeParseInfo.kind op) a top q bitBase x i n width side rs old
      (TemporarySideJournal.observe c) →
    i = edit.start → beforeTokens = edit.old → afterTokens = edit.new →
    before.length = edit.old.length → n = edit.old.length →
    rs.map (fun r => decode r.2) = edit.new → a.R = RangeTree.RAM.cap σ →
    bank < RangeTree.RAM.cap σ → 2 < w → 2*j < 2^w → 2*H < 2^w →
    8*(NativeSelectEditPass.loadCursor.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeSelectEditPass.loadMode.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeAdvanceEditPatchHeader.selectBank.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    (c.mem NativeAdvanceEditPatchHeader.patchBase).toNat = bank →
    let p := NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
      radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers p.current.top
      p.current.U p.current.row p.current.original p.current.old p.decode p.name p.current.cut
      p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe c) →
    p.current.row.half = NativeEditDirectoryStep.halfMode p.op →
    8*((NativePrepareEditPatchBuffers.program p.op).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    NativeExecutePatchPair.WordWidth σ w p.edges →
    (∀ (d : DynBrooks.Config w), (∀ k,128≤k→d.mem k=c.mem k) → d.coinPos=c.coinPos →
      ∀ (v : DynBrooks.Config w), NativeExecuteEditLayer.BankFrame p d v →
      ∀ z, PreparedReady σ p v z) →
    (∀ (d : DynBrooks.Config w), (∀ k,128≤k→d.mem k=c.mem k) → d.coinPos=c.coinPos →
      ∀ (v : DynBrooks.Config w) (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol)
        (v' z : DynBrooks.Config w),
        let b := p.relay so sn L' L''
        NativeExecuteEditLayer.BankFrame p d v →
        NativeExecuteEditLayer.Emitted p b wo wn root v v' →
        NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn root v v' →
        NativeExecuteEditLayer.FinishReady σ N base (p.update wo wn) b W cache ω v') →
    NativeExecuteEditLayer.BankFrame p c u →
    ∃ p : NativeExecuteEditLayer.Plan,
      p = NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
        radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary ∧
      NativeEditLayerMeaning.Aligned p edit ∧
      NativeEditDirectoryStepOrigin.Ready σ N base p W cache ω c

end DynApproxIdx.Main.NativeParseLevelsCompilerScheduleReady


