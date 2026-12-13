-- Prove2me | Definitions.hex_f5.hex_da.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeFromGlobalReferenceBounds
-- name    : DynApproxIdx_Main_NativeGoodPreparedContextEdgeFromGlobalReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:49:26.027922+00:00
-- url     : https://prove2.me/theorems/f5dabd65-ed7d-539d-a515-cbca43b3faf0
-- title:
--   The live parse image and global ID bounds certify edit-context edges
-- statement:
--   When the persistent parse image supplies faithful stored contexts and a maintained invariant bounds all their identifiers within the shared vocabulary, the selected left and right edit-context edge identifiers point to entries in that vocabulary, provided the namer is canonical.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal compiler-readiness invariant for the fixed-scale dynamic parse hierarchy.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_e3.hex_55.Def_DynApproxIdx_Main_NativeParseLevelsReferenceBounds
import Definitions.hex_e7.hex_23.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFaithful

namespace DynApproxIdx.Main.NativeGoodPreparedContextEdgeFromGlobalReferenceBounds
open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsNoLetter DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.NativeParseLevels DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativeFaithfulExtend DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.PreparedParseContexts

/-- The maintained parse image supplies faithful contexts; the per-level global reference
invariant supplies bounds. Together, with a canonical namer, they certify edit-edge IDs. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
    (D H top U : ℕ) (rows : ℕ → FixedScaleController.PassRow)
    (xs : ℕ → OrderedNameTable.Table) (dones : NativeNumericFormation.Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (state : RangeTree.RAM.NatState) (L : List ParseSymbol)
    (j i : ℕ),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names state →
    NativeParseLevelsReferenceBounds.Holds H xs L →
    j < H →
    names j = NativeFaithfulExtend.vocName L →
    ∀ id, id ∈ one (NativeEditFringes.left (ops j) (names j)
      ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right (ops j) (names j)
      ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop i)) →
      ∃ z, L[id]? = some z

end DynApproxIdx.Main.NativeGoodPreparedContextEdgeFromGlobalReferenceBounds


