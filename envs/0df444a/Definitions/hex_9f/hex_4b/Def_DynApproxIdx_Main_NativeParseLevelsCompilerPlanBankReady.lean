-- Prove2me | Definitions.hex_9f.hex_4b.Def_DynApproxIdx_Main_NativeParseLevelsCompilerPlanBankReady
-- name    : DynApproxIdx_Main_NativeParseLevelsCompilerPlanBankReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T19:40:51.707239+00:00
-- url     : https://prove2.me/theorems/9f4b2ad9-8ddc-5607-b649-d99e80e27294
-- title:
--   Compiler input yields an aligned bank-ready edit plan with parent readiness
-- statement:
--   For one edited parse level, the persistent image and compiled edit input establish the directory-repair precondition. Plan seeding then aligns the measured edit with the abstract patch and provides the directory guard and bank readiness. When the measured fringe input, word-width bounds, prepared-buffer callback and bank frame are present, the same plan also satisfies the executor parent-readiness contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale dynamic approximate text indexing; measured parse repair and dual-fringe edit-layer construction.

import Definitions.hex_ff.hex_73.Def_DynApproxIdx_Main_NativeParseLevelsCompilerInput
import Definitions.hex_39.hex_d9.Def_DynApproxIdx_Main_NativeParseLevelsPlanBankReady
import Definitions.hex_13.hex_e4.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReady

namespace DynApproxIdx.Main.NativeParseLevelsCompilerPlanBankReady
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput NativeParseLevelsPlanSeed
open NativeEditDirectoryStep NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers NativeExecutePatchPair
open NativeEditLayerBankFrameParentReady DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

/-- Combine the persistent-image/compiler-input bridge with plan seeding and bank readiness.
The result is the concrete selected plan aligned with the abstract edit and ready for execution. -/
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
    NativeExecuteEditLayer.BankFrame p c u →
    ∃ p : NativeExecuteEditLayer.Plan,
      p = NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
        radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary ∧
      NativeEditLayerMeaning.Aligned p edit ∧
      NativeEditDirectoryStep.Guard σ D j H row c ∧ NativeExecuteEditLayer.BankReady σ p c ∧
      NativeExecuteEditLayer.ParentReady σ p u

end DynApproxIdx.Main.NativeParseLevelsCompilerPlanBankReady


