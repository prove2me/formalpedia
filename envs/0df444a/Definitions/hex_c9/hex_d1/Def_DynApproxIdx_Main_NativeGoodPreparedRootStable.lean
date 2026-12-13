-- Prove2me | Definitions.hex_c9.hex_d1.Def_DynApproxIdx_Main_NativeGoodPreparedRootStable
-- name    : DynApproxIdx_Main_NativeGoodPreparedRootStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T06:10:24.396208+00:00
-- url     : https://prove2.me/theorems/c9d120cc-97fa-5f24-bda7-8786881e5a8a
-- title:
--   The selected parse root is stable through preparation
-- statement:
--   If a compiler root is taken from the selected parse directory entry, then stable scans, bank selection, and separated patch-buffer preparation preserve its value.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse directory and patch-buffer memory layout.

import Definitions.hex_82.hex_1d.Def_DynApproxIdx_Main_NativeGoodBankFramePreservesParseImage
import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers

namespace DynApproxIdx.Main.NativeGoodPreparedRootStable
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeExecuteEditLayer NativePrepareEditPatchBuffers
open NativeNumericFormation NativeMeasuredSplice OrderedNameTable DualPatchFringes
open NativePatchWindowLoad RangeTree.RAM

/-- The compiler root read from the selected directory entry stays unchanged through a stable
scan, the bank-selection frame, and separated patch-buffer preparation. -/
def Spec : Prop :=
  ∀ {w : ℕ} (H D top U j : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (c d v z : DynBrooks.Config w) (p : NativeExecuteEditLayer.Plan)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (op : FragmentPass)
    (i bo bn root : ℕ)
    (before after : List ℕ) (width : ℕ → ℕ) (side : ℕ → Bool),
    NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    j < H → top ≤ U →
    (∀ k, 128 ≤ k → d.mem k = c.mem k) →
    NativeExecuteEditLayer.BankFrame p d v →
    DualPatchFringes.scratch U + 67 ≤ bo - 3 →
    DualPatchFringes.scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs j) (decs j) (names j)
      before after width side (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) →
    root = (TemporarySideJournal.observe c).mem (rowAddress D j) →
    root = (TemporarySideJournal.observe z).mem (rowAddress D j)

end DynApproxIdx.Main.NativeGoodPreparedRootStable


