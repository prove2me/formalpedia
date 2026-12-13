-- Prove2me | Definitions.hex_36.hex_15.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedLayoutFromGlobalReferences
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedLayoutFromGlobalReferences
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:56:10.286184+00:00
-- url     : https://prove2.me/theorems/3615518e-4969-53cf-8f56-0d6af9bdf160
-- title:
--   The live reference invariant supplies edge membership for the prepared layout
-- statement:
--   The canonical prepared-layout assembler requires evidence that every selected old and new parse-context edge identifier points into a shared vocabulary. The live parse image and its per-level global ID bound provide this evidence, so the layout follows from the remaining physical geometry and bit-plane conditions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal compiler-readiness invariant for the fixed-scale dynamic parse hierarchy.

import Definitions.hex_00.hex_87.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedLayoutAssembly
import Definitions.hex_e3.hex_55.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBounds
import Definitions.hex_f5.hex_da.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeFromGlobalReferenceBounds

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutFromGlobalReferences
open DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutAssembly
open DynApproxIdx.Main.NativeGoodPreparedContextEdgeFromGlobalReferenceBounds
open DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsReferenceBounds DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.NativePatchRelay DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeFaithfulExtend

/-- The vocabulary premise of the prepared layout assembler follows from the maintained live
parse image and the global reference-bound invariant. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (L : List ParseSymbol) (j i bo bn : ℕ) (before after : List ℕ),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    NativeParseLevelsReferenceBounds.Holds H xs L →
    j < H →
    names j = NativeFaithfulExtend.vocName L →
    windowData U (rows j) D j H i before.length after.length bo bn s.mem →
    i < (arenaAt ops arenas j).R →
    before.length < (arenaAt ops arenas j).R →
    after.length < (arenaAt ops arenas j).R →
    Band (arenaAt ops arenas j).R bo before →
    Band (arenaAt ops arenas j).R bn after →
    scratch U + 67 ≤ bo - 3 →
    scratch U + 67 ≤ bn - 3 →
    (∀ z, active bo before.length z → ¬active bn after.length z) →
    NativePatchRelay.widthPlane (widths U) s.mem L →
    (∀ id, id ∈ one
      (NativeEditFringes.left (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop
          (i + before.length))) → s.mem (sideBase U H (rows j) + id) = 0) →
    (∀ id, id ∈ one
      (NativeEditFringes.left (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop
          (i + before.length))) →
      id + 1 < (arenaAt ops arenas j).R ∧ NativePatchRelay.spelling L id < (arenaAt ops arenas j).R ∧
      widths U + id < (arenaAt ops arenas j).R ∧ sideBase U H (rows j) + id < (arenaAt ops arenas j).R) →
    (∀ id, id ∈ one
      (NativeEditFringes.left (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop
          (i + before.length))) → widths U + id < scratch U) →
    (∀ id, id ∈ one
      (NativeEditFringes.left (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop
          (i + before.length))) →
      ¬active bo before.length (widths U + id) ∧ ¬active bo before.length (sideBase U H (rows j) + id) ∧
      ¬active bn after.length (widths U + id) ∧ ¬active bn after.length (sideBase U H (rows j) + id)) →
    NativeGoodCanonicalPreparedPatchInput.Layout (ops j) (arenaAt ops arenas j) D j H top U (rows j) (xs j)
      (doneAt ops dones j) (decs j) (names j) i bo bn before after
      (NativePatchRelay.spelling L) (fun _ => false) s

end DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutFromGlobalReferences


