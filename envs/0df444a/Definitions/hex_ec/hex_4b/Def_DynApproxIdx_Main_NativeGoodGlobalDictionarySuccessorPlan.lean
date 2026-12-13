-- Prove2me | Definitions.hex_ec.hex_4b.Def_DynApproxIdx_Main_NativeGoodGlobalDictionarySuccessorPlan
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionarySuccessorPlan
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:23:37.065153+00:00
-- url     : https://prove2.me/theorems/ec4b41ce-fa49-5ca7-9396-1d5b7f3bc4eb
-- title:
--   A compiler plan seeded from the preceding publication inherits its modeled global dictionary and old parse semantics
-- statement:
--   After a layer publishes its updated global name table and extended vocabulary, a successor compiler plan seeded with those outputs has a modeled table and preserves all previously valid token spellings and fragment-edge matches.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Global vocabulary continuity for successive parse-level edits in Theorem 1.1.

import Definitions.hex_67.hex_34.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryEmittedSemantics

namespace DynApproxIdx.Main.NativeGoodGlobalDictionarySuccessorPlan
open NativeExecuteEditLayer NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission

/-- The next compiler layer, seeded with the just-published global dictionary and vocabulary,
starts with a modeled table and retains the old level's token and boundary semantics. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p next : Plan) (b : RelayData) (wo wn root : ℕ)
    (s d : DynBrooks.Config bits) (ids : List ℕ) (text : List ParseSymbol)
    (lower upper : Edge) (left right : Option FragmentRow),
    Emitted p b wo wn root s d →
    next.dictionary = (pack b.newTable b.newRows).2 → next.vocabulary = b.L'' →
    spells p.vocabulary ids text → edgeMatches p.vocabulary lower left →
    edgeMatches p.vocabulary upper right →
    models next.dictionary next.vocabulary ∧ spells next.vocabulary ids text ∧
      edgeMatches next.vocabulary lower left ∧ edgeMatches next.vocabulary upper right

end DynApproxIdx.Main.NativeGoodGlobalDictionarySuccessorPlan


