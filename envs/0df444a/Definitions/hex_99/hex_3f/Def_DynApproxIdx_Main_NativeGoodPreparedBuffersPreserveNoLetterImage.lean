-- Prove2me | Definitions.hex_99.hex_3f.Def_DynApproxIdx_Main_NativeGoodPreparedBuffersPreserveNoLetterImage
-- name    : DynApproxIdx_Main_NativeGoodPreparedBuffersPreserveNoLetterImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T17:37:55.458186+00:00
-- url     : https://prove2.me/theorems/993fbb33-52f3-5f5d-becd-46da4fc6b50f
-- title:
--   Preserve the parse image while preparing edit buffers
-- statement:
--   Suppose a dynamic parse image has no unrepresented letter, and the directory and companion cells lie below the scratch areas used to prepare a pair of edit windows. If the native preparation routine constructs the old and new patch buffers in separated workspace, then the parse image remains valid after that routine. This lemma isolates the memory-frame step needed to connect prepared edit input to the maintained hierarchy.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_f8.hex_99.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterFrame
import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers

namespace DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage
open FixedScaleController DirectoryParseRepair NativeParseLevels NativeParseLevelsNoLetter
open NativeParseLevelsNoLetterFrame NativePrepareEditPatchBuffers NativeMeasuredSplice
open OrderedNameTable MeasuredSpliceCompanion DualPatchFringes NativeEditFringes
open NativeNumericFormation (Pass)
open RangeTree.RAM

/-- A prepared dual-fringe buffer run preserves the persistent no-letter parse image when
its directory and companion planes lie below the scratch and window regions. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (s d : NatState) (op : FragmentPass) (i bo bn : ℕ)
    (before after : List ℕ) (w : ℕ → ℕ) (side : ℕ → Bool),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ D → 160 ≤ U → top ≤ U →
    (∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < scratch U + 26) →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs 0) (decs 0) (names 0)
      before after w side s d →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodPreparedBuffersPreserveNoLetterImage


