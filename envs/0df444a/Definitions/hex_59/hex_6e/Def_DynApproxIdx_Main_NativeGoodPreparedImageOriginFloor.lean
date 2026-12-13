-- Prove2me | Definitions.hex_59.hex_6e.Def_DynApproxIdx_Main_NativeGoodPreparedImageOriginFloor
-- name    : DynApproxIdx_Main_NativeGoodPreparedImageOriginFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:42:47.141177+00:00
-- url     : https://prove2.me/theorems/596e5bf4-29cc-558c-97b8-ef3e757e9bbb
-- title:
--   Prepared dictionaries retain an origin signature floor
-- statement:
--   After separated patch buffers are prepared, if a compiler plan uses the selected parse level's dictionary and directory root, all signatures reachable from that root remain above the source floor even after the root is placed in register 50.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and per-mode high-water invariant.

import Definitions.hex_23.hex_4a.Def_DynApproxIdx_Main_NativeGoodStandardPreparedLevelBuffersPreserveImage
import Definitions.hex_e8.hex_07.Def_DynApproxIdx_Main_NativeParseLevelsImageSignatureSourceFloor

namespace DynApproxIdx.Main.NativeGoodPreparedImageOriginFloor
open FixedScaleController DirectoryParseRepair NativeGoodStandardPreparedLevelBuffersPreserveImage
open NativeParseLevelsNoLetter NativeParseLevelsImageSignatureSourceFloor NativeParseLevels
open NativePrepareEditPatchBuffers NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open DualPatchFringes SignatureArena SignatureProvenance RangeTree.RAM

/-- After separated buffers are prepared in a standard arena, the parse image still supplies
the old dictionary's signature floor when the compiler root is the selected directory root. -/
def Spec : Prop :=
  ∀ (R B jobs U H : ℕ) (ops : ℕ → FragmentPass) (arenas : Pass → Arena),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    ∀ (D top : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table)
      (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
      (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
      (j : ℕ) (op : FragmentPass) (i bo bn root : ℕ)
      (dictionary : Table) (before after : List ℕ)
      (w : ℕ → ℕ) (side : ℕ → Bool),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    j < H →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    160 ≤ D → 160 ≤ U → top ≤ U →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    NativePrepareEditPatchBuffers.Result op U i bo bn (xs j) (decs j) (names j)
      before after w side s d →
    dictionary = xs j →
    root = d.mem (rowAddress D j) →
    ∀p ∈ SignatureProvenance.optional (d.put 50 root) 50 dictionary, 160 ≤ p

end DynApproxIdx.Main.NativeGoodPreparedImageOriginFloor


