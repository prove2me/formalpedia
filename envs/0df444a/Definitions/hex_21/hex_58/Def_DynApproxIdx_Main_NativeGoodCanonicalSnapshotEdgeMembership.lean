-- Prove2me | Definitions.hex_21.hex_58.Def_DynApproxIdx_Main_NativeGoodCanonicalSnapshotEdgeMembership
-- name    : DynApproxIdx_Main_NativeGoodCanonicalSnapshotEdgeMembership
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:09:41.114225+00:00
-- url     : https://prove2.me/theorems/21588fe0-ce9f-59aa-9ad8-ba1761689019
-- title:
--   Canonical level snapshots establish global parse-context edge membership
-- statement:
--   Suppose each parse level has a modeled vocabulary snapshot that is a prefix of the current global vocabulary, and its decoder and namer are canonical for that snapshot. Then each selected parse-context edge identifier points to the same symbol in the current global vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal compiler-readiness invariant for the fixed-scale dynamic parse hierarchy.

import Definitions.hex_ac.hex_58.Def_DynApproxIdx_Main_NativeParseLevelCanonicalVocabularySnapshots
import Definitions.hex_7c.hex_02.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeSnapshot

namespace DynApproxIdx.Main.NativeGoodCanonicalSnapshotEdgeMembership
open NativeParseLevelCanonicalVocabularySnapshots NativeGoodPreparedContextEdgeSnapshot
open NativeEditFringes DualPatchFringes NativeRunBoundaries

/-- The maintained canonical snapshot invariant supplies both the level's old vocabulary model
and canonical edge maps, so its selected edge IDs are valid in the current global vocabulary. -/
def Spec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → OrderedNameTable.Table)
    (snapshots : ℕ → List ParseSymbol)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ)
    (global : List ParseSymbol) (j : ℕ) (op : FragmentPass) (i id : ℕ),
    NativeParseLevelCanonicalVocabularySnapshots.Holds H xs snapshots decs names global →
    j < H →
    id ∈ one (NativeEditFringes.left op (names j)
      ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).take i)) ++
      one (NativeEditFringes.right op (names j)
      ((NativeEditFringes.sequence (decs j) (DualPatchFringes.form (xs j))).drop i)) →
    ∃ z, global[id]? = some z

end DynApproxIdx.Main.NativeGoodCanonicalSnapshotEdgeMembership


