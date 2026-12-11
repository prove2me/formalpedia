-- Prove2me | Definitions.hex_02.hex_be.Def_DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReadyNoLetter
-- name    : DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReadyNoLetter
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T22:17:16.433504+00:00
-- url     : https://prove2.me/theorems/02be7c4b-7c6f-5037-8bf7-15518da554d9
-- title:
--   The non-letter physical compiler input yields origin-aware schedule readiness
-- statement:
--   The strengthened parse image provides the old dictionary source-key premise required by the edit compiler. With the remaining physical compiler facts, measured edit alignment, dual-fringe input, prepared-buffer callbacks, and finish-cache callback, the existing origin-aware readiness constructor produces a plan aligned with the edit and ready for the directory schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_3b.hex_a7.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanOriginReady
import Definitions.hex_c9.hex_6b.Def_DynApproxIdx_Main_NativeEditLayerOriginReadyStable
import Definitions.hex_c2.hex_e2.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInputNoLetter

namespace DynApproxIdx.Main.NativeParseLevelsCompilerScheduleReadyNoLetter
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsNoLetter NativeParseLevelsCompilerInput
  NativeParseLevelsCompilerInputNoLetter NativeParseLevelsPlanSeed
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
    NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j → decode = decs j →
    DirectoryParseRepair.before j H D top U i n q rs.length row
      (TemporarySideJournal.observe c).mem →
    DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) old →
    a.jobs = 67*U → bitBase = DirectoryParseRepair.sideBase U H row →
    PhysicalInput (NativeParseInfo.kind op) a top q bitBase x i n width side rs old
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

end DynApproxIdx.Main.NativeParseLevelsCompilerScheduleReadyNoLetter


