-- Prove2me | Definitions.hex_49.hex_d0.Def_DynApproxIdx_Main_NativeGoodPreparedOriginFloorFromBankFrame
-- name    : DynApproxIdx_Main_NativeGoodPreparedOriginFloorFromBankFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:53:35.671581+00:00
-- url     : https://prove2.me/theorems/49d077f8-2975-5e7e-85e2-8462792c5fe7
-- title:
--   The compiler origin floor follows from prepared parse frames
-- statement:
--   If a compiler plan uses the selected parse level's dictionary and directory root, then stable scans, bank selection, and separated patch-buffer preparation preserve the origin floor required by the origin-aware compiler callback.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and origin-aware compiler schedule.

import Definitions.hex_82.hex_1d.Def_DynApproxIdx_Main_NativeGoodBankFramePreservesParseImage
import Definitions.hex_59.hex_6e.Def_DynApproxIdx_Main_NativeGoodPreparedImageOriginFloor
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeGoodPreparedOriginFloorFromBankFrame
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsNoLetter NativeParseLevelsInit
open NativeExecuteEditLayer NativeGoodBankFramePreservesParseImage NativeGoodPreparedImageOriginFloor
open NativePrepareEditPatchBuffers NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open DualPatchFringes RangeTree.RAM

/-- Compose the stable-scan/bank frame with separated buffer preparation to establish the
origin signature floor required by a compiler-seeded prepared callback. -/
def Spec : Prop :=
  ∀ {w : ℕ} (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (c d v z : Config w) (p : Plan)
    (D top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (j : ℕ) (op : FragmentPass)
    (i bo bn root : ℕ) (dictionary : Table) (before after : List ℕ)
    (width : ℕ → ℕ) (side : ℕ → Bool),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names
      (TemporarySideJournal.observe c) →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ U → top ≤ U → j < H →
    (∀ k, 128 ≤ k → d.mem k = c.mem k) →
    NativeExecuteEditLayer.BankFrame p d v →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs j) (decs j) (names j)
      before after width side (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) →
    dictionary = xs j → root = (TemporarySideJournal.observe z).mem (rowAddress D j) →
    ∀ record ∈ SignatureProvenance.optional
      ((SignatureArena.observe z).put 50 root) 50 dictionary, 160 ≤ record

end DynApproxIdx.Main.NativeGoodPreparedOriginFloorFromBankFrame


