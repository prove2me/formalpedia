-- Prove2me | Definitions.hex_23.hex_4a.Def_DynApproxIdx_Main_NativeGoodStandardPreparedLevelBuffersPreserveImage
-- name    : DynApproxIdx_Main_NativeGoodStandardPreparedLevelBuffersPreserveImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T21:19:39.599735+00:00
-- url     : https://prove2.me/theorems/234a1cb0-ba34-5d55-b791-e7152ff3b845
-- title:
--   Standard-layout prepared buffers preserve the parse image at every level
-- statement:
--   In the standard run and pair arenas, preparing separated old and new patch buffers at any selected compressed parse level preserves the persistent no-letter parse image, under the stated scale and directory bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_36.hex_3c.Def_DynApproxIdx_Main_NativeGoodPreparedLevelBuffersPreserveImage
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeGoodStandardPreparedLevelBuffersPreserveImage
open NativeGoodPreparedLevelBuffersPreserveImage NativeParseLevels NativeParseLevelsInit
open NativeNumericFormation NativeMeasuredSplice
open FixedScaleController DirectoryParseRepair NativeParseLevelsNoLetter
open OrderedNameTable NativePrepareEditPatchBuffers DualPatchFringes RangeTree.RAM

/-- In the standard run and pair arenas, preparing separated patch buffers at any selected
level preserves the persistent no-letter parse image without restating companion-plane bounds. -/
def Spec : Prop :=
  ∀ (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    ∀ (D top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
      (j : ℕ) (op : FragmentPass) (i bo bn : ℕ) (before after : List ℕ)
      (w : ℕ → ℕ) (side : ℕ → Bool),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    j < H →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ D → 160 ≤ U → top ≤ U →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs j) (decs j) (names j)
      before after w side s d →
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names d

end DynApproxIdx.Main.NativeGoodStandardPreparedLevelBuffersPreserveImage


