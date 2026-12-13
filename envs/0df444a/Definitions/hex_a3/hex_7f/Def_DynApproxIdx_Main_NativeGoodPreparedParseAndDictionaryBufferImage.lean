-- Prove2me | Definitions.hex_a3.hex_7f.Def_DynApproxIdx_Main_NativeGoodPreparedParseAndDictionaryBufferImage
-- name    : DynApproxIdx_Main_NativeGoodPreparedParseAndDictionaryBufferImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:52:10.429693+00:00
-- url     : https://prove2.me/theorems/a37f6f07-87c9-5cf5-b1a3-0583826b7770
-- title:
--   The parse image and separate global dictionary image are preserved together by prepared buffer construction
-- statement:
--   A dual-fringe buffer-preparation run leaves both the no-letter per-level parse image and the separate global dictionary image intact at the same resulting memory state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent parse and global name dictionary preparation invariant in Theorem 1.1.

import Definitions.hex_99.hex_3f.Def_DynApproxIdx_Main_NativeGoodPreparedBuffersPreserveNoLetterImage
import Definitions.hex_55.hex_cf.Def_DynApproxIdx_Main_NativeGoodPreparedGlobalDictionaryImage

namespace DynApproxIdx.Main.NativeGoodPreparedParseAndDictionaryBufferImage
open NativeParseLevelsNoLetter NativeGoodGlobalDictionaryImage
open NativeGoodPreparedBuffersPreserveNoLetterImage NativeGoodPreparedGlobalDictionaryImage
open NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair
open NativePrepareEditPatchBuffers OrderedNameTable DualPatchFringes RangeTree.RAM
open NativeParseLevels (arenaAt)
open MeasuredSpliceCompanion (base)

/-- The selected-level parse image and the separate global dictionary image both survive the
same prepared buffer operation. -/
def Spec : Prop :=
  ∀ (σ B : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
    (op : FragmentPass) (i bo bn : ℕ) (before after : List ℕ)
    (width : ℕ → ℕ) (side : ℕ → Bool),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    Holds σ B top s →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ D → 160 ≤ U → top ≤ U →
    (∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < scratch U + 26) →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs 0) (decs 0) (names 0)
      before after width side s d →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d ∧
      Holds σ B top d

end DynApproxIdx.Main.NativeGoodPreparedParseAndDictionaryBufferImage


