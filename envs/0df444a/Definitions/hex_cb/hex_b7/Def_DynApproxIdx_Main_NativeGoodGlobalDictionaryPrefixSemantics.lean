-- Prove2me | Definitions.hex_cb.hex_b7.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPrefixSemantics
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryPrefixSemantics
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:11:40.813696+00:00
-- url     : https://prove2.me/theorems/cbb7e081-3b8e-524a-81a4-a9286be479b4
-- title:
--   Appending vocabulary entries preserves meanings of old global names and fragment edges
-- statement:
--   If a global parse vocabulary is extended by appending entries, then identifiers already present in the old vocabulary keep the same spelling in the extended vocabulary. Consequently, token spellings and both fragment-edge matches remain valid.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Vocabulary stability fact used in the proof of Theorem 1.1.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryPrefixSemantics
open NumericParsePass NativePatchEmission NativeExecutePatchPair NativeRunBoundaries

/-- When a dictionary vocabulary grows by appending names, the old window's token
spelling and edge matches remain valid under the extended global vocabulary. -/
def Spec : Prop :=
  ∀ (L L' : List ParseSymbol) (ids : List ℕ) (text : List ParseSymbol)
    (lower upper : Edge) (left right : Option FragmentRow),
    L <+: L' → spells L ids text → edgeMatches L lower left → edgeMatches L upper right →
    spells L' ids text ∧ edgeMatches L' lower left ∧ edgeMatches L' upper right

end DynApproxIdx.Main.NativeGoodGlobalDictionaryPrefixSemantics


