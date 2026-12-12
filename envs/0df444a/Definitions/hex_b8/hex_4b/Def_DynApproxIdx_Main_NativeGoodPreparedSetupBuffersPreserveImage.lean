-- Prove2me | Definitions.hex_b8.hex_4b.Def_DynApproxIdx_Main_NativeGoodPreparedSetupBuffersPreserveImage
-- name    : DynApproxIdx_Main_NativeGoodPreparedSetupBuffersPreserveImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T17:58:48.572082+00:00
-- url     : https://prove2.me/theorems/b84b581b-8ba6-5f66-9d4e-e27d98c84997
-- title:
--   Preserve the parse image through first edit setup and buffer preparation
-- statement:
--   In the standard run and pair arenas, the edit-start pointer and header setup writes only low control cells. If the parse image holds after ingress, and the two prepared patch windows begin beyond the parser scratch area, then installing their pointers and running the native patch-buffer preparation preserves the full parse image through the resulting state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_ff.hex_3b.Def_DynApproxIdx_Main_NativeGoodStandardPreparedBuffersPreserveImage
import Definitions.hex_87.hex_07.Def_DynApproxIdx_Main_NativeGoodDistinctPointerInstall

namespace DynApproxIdx.Main.NativeGoodPreparedSetupBuffersPreserveImage
open NativeGoodStandardPreparedBuffersPreserveImage NativeParseLevelsInit
open NativeParseLevelsNoLetter NativeNumericFormation NativeMeasuredSplice
open FixedScaleController DirectoryParseRepair NativePrepareEditPatchBuffers
open OrderedNameTable DualPatchFringes RangeTree.RAM

/-- A pointer/header setup followed by actual patch-buffer preparation preserves the full
standard-arena parse image, starting from the post-ingress state. -/
def Spec : Prop :=
  ∀ (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    ∀ (D top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ) (final d' dOut : NatState)
      (op : FragmentPass) (i bo bn : ℕ) (before after : List ℕ)
      (w : ℕ → ℕ) (side : ℕ → Bool),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names final →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ D → 160 ≤ U → top ≤ U →
    BEval R (Cmd.seq (NativeGoodDistinctPointerInstall.program bo bn)
      (.store (.lit (header + 7)) (.lit U))) final 3 d' →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs 0) (decs 0) (names 0)
      before after w side d' dOut →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names dOut

end DynApproxIdx.Main.NativeGoodPreparedSetupBuffersPreserveImage


