-- Prove2me | Definitions.hex_e7.hex_23.Def_DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFaithful
-- name    : DynApproxIdx_Main_NativeGoodPreparedContextEdgeVocabularyFaithful
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:37:03.714918+00:00
-- url     : https://prove2.me/theorems/e72303e5-a3cb-5e8e-bb2d-5500526964a8
-- title:
--   Faithful parse contexts with bounded references yield vocabulary edge membership
-- statement:
--   If every identifier used in a stored parse tree is within the canonical vocabulary range and every stored tree has faithful parse contexts, then the identifiers selected at the two edit-context edges point to entries in that vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal compiler-readiness invariant for the fixed-scale dynamic parse hierarchy.

import Definitions.hex_29.hex_74.Def_DynApproxIdx_Main_NativeGoodPreparedDecoderRebase
import Definitions.hex_35.hex_b0.Def_DynApproxIdx_Main_NativeFaithfulExtend

namespace DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabularyFaithful
open NativeEditFringes DualPatchFringes OrderedNameTable SignatureArena
open NativeGoodPreparedDecoderRebase NativeFaithfulExtend NativeRunBoundaries PreparedParseContexts

/-- Faithful entries in a parse tree, together with a canonical vocabulary namer, ensure every
symbol selected at either parse-context edge is present at its canonical index. -/
def Spec : Prop :=
  ∀ (op : FragmentPass) (x : OrderedNameTable.Table)
    (decode : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (L : List ParseSymbol) (i : ℕ),
    (∀ t ∈ x, PreparedParseContexts.faithful op decode name (SignatureArena.encode t)) →
    (∀ t ∈ x, ∀ q, NativeGoodPreparedDecoderRebase.Uses q (SignatureArena.encode t) → q < L.length) →
    name = NativeFaithfulExtend.vocName L →
    ∀ id, id ∈ one
      (NativeEditFringes.left op name
        ((NativeEditFringes.sequence decode (DualPatchFringes.form x)).take i)) ++
      one (NativeEditFringes.right op name
        ((NativeEditFringes.sequence decode (DualPatchFringes.form x)).drop i)) →
      ∃ z, L[id]? = some z

end DynApproxIdx.Main.NativeGoodPreparedContextEdgeVocabularyFaithful


