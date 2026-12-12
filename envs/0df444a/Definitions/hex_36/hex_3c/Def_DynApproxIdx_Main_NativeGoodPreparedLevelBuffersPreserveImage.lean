-- Prove2me | Definitions.hex_36.hex_3c.Def_DynApproxIdx_Main_NativeGoodPreparedLevelBuffersPreserveImage
-- name    : DynApproxIdx_Main_NativeGoodPreparedLevelBuffersPreserveImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T21:13:07.036377+00:00
-- url     : https://prove2.me/theorems/363c9d66-e8d4-5a6c-8cc3-cd86444ee85b
-- title:
--   Prepared edit buffers preserve the persistent parse image at every level
-- statement:
--   If an edit's old and new physical patch buffers are prepared at a selected compressed parse level, the persistent directory and companion planes still represent the same no-letter parse image, under the stated separation bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers

namespace DynApproxIdx.Main.NativeGoodPreparedLevelBuffersPreserveImage
open FixedScaleController DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter
open NativeParseLevelsNoLetterFrame NativePrepareEditPatchBuffers NativeMeasuredSplice
open OrderedNameTable MeasuredSpliceCompanion DualPatchFringes NativeEditFringes
open NativeNumericFormation (Pass)
open RangeTree.RAM

/-- Preparing the two physical patch buffers at any selected parse level preserves the
persistent no-letter image, provided directory and companion cells stay outside the scratch
and patch-window regions. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (s d : NatState) (j : ℕ) (op : FragmentPass) (i bo bn : ℕ)
    (before after : List ℕ) (w : ℕ → ℕ) (side : ℕ → Bool),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    j < H →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ D → 160 ≤ U → top ≤ U →
    (∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < scratch U + 26) →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs j) (decs j) (names j)
      before after w side s d →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodPreparedLevelBuffersPreserveImage


