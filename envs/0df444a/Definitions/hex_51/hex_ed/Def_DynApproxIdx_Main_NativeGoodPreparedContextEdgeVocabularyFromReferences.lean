-- Prove2me | Definitions.hex_51.hex_ed.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFromReferences
-- name    : DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFromReferences
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:43:15.02501+00:00
-- url     : https://prove2.me/theorems/51ed82fb-3035-564d-abcb-14336d56ba6d
-- title:
--   Flattened reference bounds yield canonical context-edge membership
-- statement:
--   If every identifier in a stored parse table is within a canonical vocabulary, and its parse contexts are faithful, then both selected edit-context edge identifiers point to entries in that vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal compiler-readiness invariant for the fixed-scale dynamic parse hierarchy.

import Definitions.hex_e7.hex_23.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFaithful

namespace DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabularyFromReferences
open NativeGoodPreparedContextEdgeVocabularyFaithful NativeGoodPreparedDecoderRebase
open MeasuredSequence OrderedNameTable SignatureArena PreparedParseContexts
open NativeEditFringes DualPatchFringes NativeFaithfulExtend
open NativeRunBoundaries (one)

/-- A bound on the identifiers in the flattened stored table is enough to certify the
canonical vocabulary membership of its selected edit-context edge symbols. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (x : OrderedNameTable.Table)
    (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (L : List ParseSymbol) (i : ℕ),
    (∀ t ∈ x, PreparedParseContexts.faithful op decode name (SignatureArena.encode t)) →
    (∀ e ∈ MeasuredSequence.flatten x, e.2 < L.length) →
    name = NativeFaithfulExtend.vocName L →
    ∀ id, id ∈ one (NativeEditFringes.left op name
      ((NativeEditFringes.sequence decode (DualPatchFringes.form x)).take i)) ++
      one (NativeEditFringes.right op name
      ((NativeEditFringes.sequence decode (DualPatchFringes.form x)).drop i)) →
      ∃ z, L[id]? = some z

end DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabularyFromReferences


