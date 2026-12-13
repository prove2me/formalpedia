-- Prove2me | Definitions.hex_00.hex_87.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedLayoutAssembly
-- name    : DynApproxIdx_Main_NativeGoodCanonicalPreparedLayoutAssembly
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T12:04:10.737633+00:00
-- url     : https://prove2.me/theorems/00879ad2-a9bf-5f69-8994-fde76e5c1dd1
-- title:
--   A maintained parse image supplies the persistent fields of the canonical patch layout
-- statement:
--   For a maintained no-letter parse image, select one level and fix its edit windows. The image directly supplies the arena bounds, directory row, placed dictionary, healthy parse tree, root and lookup readiness, and faithful decode context. If the relocated windows satisfy their geometric bounds and the canonical width and side planes supply the edge cells, these facts assemble the complete physical layout required by the prepared patch compiler.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale parse-level update construction in Sections 3 and 9.

import Definitions.hex_3a.hex_29.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedPatchInput
import Definitions.hex_bb.hex_b5.Def_DynApproxIdx_Main_NativeGoodCanonicalEdgeCells

namespace DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutAssembly
open NativeGoodCanonicalPreparedPatchInput NativeParseLevelsNoLetter NativeParseLevels
open NativeGoodCanonicalEdgeCells NativeEditFringes DualPatchFringes
open NativePatchRelay NativeNumericFormation NativeMeasuredSplice OrderedNameTable
open FixedScaleController (PassRow)
open DirectoryParseRepair SignatureArena NativeRunBoundaries RangeTree.RAM

/-- Assemble the physical parse-level facts from the maintained image with the edit-specific
window geometry and canonical edge-plane facts. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (j i bo bn : ℕ) (before after : List ℕ) (L : List ParseSymbol),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    j < H →
    windowData U (rows j) D j H i before.length after.length bo bn s.mem →
    i < (arenaAt ops arenas j).R → before.length < (arenaAt ops arenas j).R →
    after.length < (arenaAt ops arenas j).R →
    Band (arenaAt ops arenas j).R bo before → Band (arenaAt ops arenas j).R bn after →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    (∀ z, active bo before.length z → ¬active bn after.length z) →
    (∀ id, id ∈ one
      (NativeEditFringes.left (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right (ops j) (names j)
        ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop
          (i + before.length))) → ∃ x, L[id]? = some x) →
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
    Layout (ops j) (arenaAt ops arenas j) D j H top U (rows j) (xs j)
      (doneAt ops dones j) (decs j) (names j) i bo bn before after
      (NativePatchRelay.spelling L) (fun _ => false) s

end DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutAssembly


