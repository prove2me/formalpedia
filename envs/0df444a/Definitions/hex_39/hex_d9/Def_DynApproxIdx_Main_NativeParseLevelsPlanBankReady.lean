-- Prove2me | Definitions.hex_39.hex_d9.Def_DynApproxIdx_Main_NativeParseLevelsPlanBankReady
-- name    : DynApproxIdx_Main_NativeParseLevelsPlanBankReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T16:41:09.119233+00:00
-- url     : https://prove2.me/theorems/39d95fc2-8343-56f0-bc7a-ab49116f9cd4
-- title:
--   Derive edit directory guard and bank readiness from the stored parse image
-- statement:
--   Given the persistent parse image and the concrete compiler input for a selected level, the seeded edit plan satisfies the directory guard and bank readiness predicates. The image provides the arena and source bounds; the compiler input provides the live pass, directory row, and control words; explicit width and bank bounds certify the machine-word operations.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_e1.hex_6e.Def_DynApproxIdx_Main_NativeParseLevelsPlanSeed
import Definitions.hex_75.hex_04.Def_DynApproxIdx_Main_NativeEditDirectoryStep

namespace DynApproxIdx.Main.NativeParseLevelsPlanBankReady
open FixedScaleController TemporarySideJournal DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsPlanSeed NativeEditDirectoryStep
open NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation NativeAdvanceEditPatchHeader
open DynBrooks RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

/-- The persistent image and compiler input give the selected plan's directory guard and bank
readiness. The only machine-specific premises are the selector word-width and patch-bank bounds. -/
def Spec : Prop :=
  ∀ {w : ℕ} (σ : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → NativeMeasuredSplice.Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (j : ℕ) (op : FragmentPass) (a : NativeMeasuredSplice.Arena) (q : ℕ) (row : PassRow)
    (x : OrderedNameTable.Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool)
    (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (c : DynBrooks.Config w)
    (radix root bank : ℕ) (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (oldMiddle newMiddle : ℕ) (before after : List ℕ)
    (beforeTokens afterTokens : MeasuredParseEndpoints.Tokens)
    (dictionary : OrderedNameTable.Table) (vocabulary : List ParseSymbol) (edit : LocalParseSplice.Patch),
    ImageWithSound ops arenas D H top U rows xs dones decs names (TemporarySideJournal.observe c) →
    DirectoryParseRepair.Input (NativeParseInfo.kind op) a j H D top U q row x i n width side rs old
      (TemporarySideJournal.observe c) →
    j < H → op = ops j → a = arenaAt ops arenas j → row = rows j → x = xs j →
    old = doneAt ops dones j → decode = decs j →
    i = edit.start → beforeTokens = edit.old → afterTokens = edit.new →
    before.length = edit.old.length → n = edit.old.length →
    rs.map (fun r => decode r.2) = edit.new → a.R = DynApproxIdx.Main.RangeTree.RAM.cap σ →
    bank < DynApproxIdx.Main.RangeTree.RAM.cap σ → 2 < w → 2*j < 2^w → 2*H < 2^w →
    8*(NativeSelectEditPass.loadCursor.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeSelectEditPass.loadMode.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(NativeAdvanceEditPatchHeader.selectBank.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    (c.mem NativeAdvanceEditPatchHeader.patchBase).toNat = bank →
    ∃ p : Plan,
      p = NativeParseLevelsPlanSeed.make op a j H D top U row x i n width side rs old
        radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens dictionary vocabulary ∧
      NativeEditLayerMeaning.Aligned p edit ∧
      NativeEditDirectoryStep.Guard σ D j H row c ∧ NativeExecuteEditLayer.BankReady σ p c
end DynApproxIdx.Main.NativeParseLevelsPlanBankReady


