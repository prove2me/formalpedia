-- Prove2me | Definitions.hex_3b.hex_a7.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanOriginReady
-- name    : DynApproxIdx_Main_NativeParseLevelsCompilerPlanOriginReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T20:20:05.235342+00:00
-- url     : https://prove2.me/theorems/3ba73969-39e1-5dde-8c73-c1f09dfe5b09
-- title:
--   An origin-aware compiler plan with bank-selected image readiness
-- statement:
--   Compose compiler-input assembly and plan seeding with the stronger provenance-aware parent callback required by origin-carrying replay. The returned plan is aligned with the abstract edit, satisfies the directory guard and bank readiness, and provides ParentReadyAt for the origin-aware edit runner.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ff.hex_73.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInput
import Definitions.hex_39.hex_d9.Def_DynApproxIdx_Main_NativeParseLevelsPlanBankReady
import Definitions.hex_9f.hex_4b.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanBankReady
import Definitions.hex_21.hex_86.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReadyAt
import Definitions.hex_d1.hex_60.Def_DynApproxIdx_Main_NativeExecuteEditLayerOrigin

namespace DynApproxIdx.Main.NativeParseLevelsCompilerPlanOriginReady
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput NativeParseLevelsPlanSeed
open NativeEditDirectoryStep NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeFinishEditPatch NativeNumericFormation
open NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers NativeExecutePatchPair NativeExecutePatchPairOrigin
open NativeEditLayerBankFrameParentReadyAt DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints
open SignatureProvenance SignatureArena

/-- Compose the image/compiler-input bridge and plan seeding with the stronger provenance-aware
parent callback required by the origin-carrying directory schedule. -/
def Spec : Prop :=
  ∀ {w : ℕ} (σ : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j : ℕ) (op : FragmentPass) (a : Arena) (q bitBase : ℕ) (row : PassRow)
    (x : OrderedNameTable.Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (c : DynBrooks.Config w)
    (radix root bank : ℕ) (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (oldMiddle newMiddle : ℕ) (before after : List ℕ)
    (beforeTokens afterTokens : MeasuredParseEndpoints.Tokens)
    (dictionary : OrderedNameTable.Table) (vocabulary : List ParseSymbol) (edit : LocalParseSplice.Patch),
    ImageWithSound ops arenas D H top U rows xs dones decs names (TemporarySideJournal.observe c) →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j → decode = decs j →
    DirectoryParseRepair.before j H D top U i n q rs.length row (TemporarySideJournal.observe c).mem →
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
    (c.mem NativeAdvanceEditPatchHeader.patchBase).toNat = bank → (u : DynBrooks.Config w) →
    let p := NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
      radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers p.current.top
      p.current.U p.current.row p.current.original p.current.old p.decode p.name p.current.cut
      p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe c) →
    8*((NativePrepareEditPatchBuffers.program p.op).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    NativeExecutePatchPair.WordWidth σ w p.edges →
    (∀ d : DynBrooks.Config w,
      NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
        p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
        (TemporarySideJournal.observe u) (TemporarySideJournal.observe d) →
      NativeExecutePatchPair.Ready σ p.radix p.current.top p.root .old p.edges p.left p.current.widths
        p.current.sides p.dictionary p.vocabulary d ∧
      NativeExecutePatchPair.ReadyAfterOld σ p.radix p.current.top p.edges p.left p.right p.current.widths
        p.current.sides p.dictionary p.vocabulary d) →
    (∀ d : DynBrooks.Config w,
      NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
        p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
        (TemporarySideJournal.observe u) (TemporarySideJournal.observe d) →
      NativeExecutePatchPairOrigin.ReadyAfterOld σ p.radix p.current.top p.root p.edges p.left p.right
        p.current.widths p.current.sides p.dictionary p.vocabulary d ∧
      ∀i∈SignatureProvenance.optional ((SignatureArena.observe d).put 50 p.root) 50 p.dictionary,160 ≤ i) →
    NativeExecuteEditLayer.BankFrame p c u →
    ∃ p : NativeExecuteEditLayer.Plan,
      p = NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
        radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary ∧
      NativeEditLayerMeaning.Aligned p edit ∧
      NativeEditDirectoryStep.Guard σ D j H row c ∧ NativeExecuteEditLayer.BankReady σ p c ∧
      NativeExecuteEditLayerOrigin.ParentReadyAt σ p u

end DynApproxIdx.Main.NativeParseLevelsCompilerPlanOriginReady


