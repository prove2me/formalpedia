-- Prove2me | Definitions.hex_ff.hex_3b.Def_DynApproxIdx_Main_NativeGoodStandardPreparedBuffersPreserveImage
-- name    : DynApproxIdx_Main_NativeGoodStandardPreparedBuffersPreserveImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T17:47:31.148178+00:00
-- url     : https://prove2.me/theorems/ff3b9f91-b2c0-5f55-9c19-8754d3d7ab0d
-- title:
--   Preserve the parse image with standard separated arenas
-- statement:
--   In the standard run and pair arenas, the companion planes are separated from the edit scratch region. Therefore, whenever the parse image is valid, its readiness bounds hold, and the two patch windows begin beyond the scratch boundary, a native edit-buffer preparation run preserves the full no-letter parse image. The result packages the memory-frame step in a form that can be used uniformly across levels.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_99.hex_3f.Def_DynApproxIdx_Main_NativeGoodPreparedBuffersPreserveNoLetterImage
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeGoodStandardPreparedBuffersPreserveImage
open NativeGoodPreparedBuffersPreserveNoLetterImage NativeParseLevels NativeParseLevelsInit
open NativeNumericFormation NativeMeasuredSplice
open FixedScaleController DirectoryParseRepair NativeParseLevelsNoLetter
open OrderedNameTable NativePrepareEditPatchBuffers DualPatchFringes RangeTree.RAM MeasuredSpliceCompanion

/-- For the standard run and pair arenas, preparing separated patch buffers preserves the
persistent no-letter parse image without requiring callers to restate companion-plane bounds. -/
def Spec : Prop :=
  ∀ (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    ∀ (D top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
      (op : FragmentPass) (i bo bn : ℕ) (before after : List ℕ)
      (w : ℕ → ℕ) (side : ℕ → Bool),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ D → 160 ≤ U → top ≤ U →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs 0) (decs 0) (names 0)
      before after w side s d →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodStandardPreparedBuffersPreserveImage


