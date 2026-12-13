-- Prove2me | Definitions.hex_67.hex_34.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryEmittedSemantics
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryEmittedSemantics
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:15:59.788198+00:00
-- url     : https://prove2.me/theorems/67344673-8860-596a-97a2-633f2cca4111
-- title:
--   The edit executor's emitted vocabulary extension preserves old spellings and edge matches
-- statement:
--   The edit executor publishes a vocabulary obtained by appending entries to the vocabulary in its plan. Every token spelling and fragment edge match valid before the edit remains valid in the final emitted vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Vocabulary stability fact used in the proof of Theorem 1.1.

import Definitions.hex_cb.hex_b7.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPrefixSemantics
import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryEmittedSemantics
open NativeExecuteEditLayer NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission

/-- The edit executor's emitted vocabulary extends the global vocabulary stored in its plan;
therefore all old token and fragment-boundary meanings are still valid after publication. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (b : RelayData) (wo wn root : ℕ)
    (s d : DynBrooks.Config bits) (ids : List ℕ) (text : List ParseSymbol)
    (lower upper : Edge) (left right : Option FragmentRow),
    Emitted p b wo wn root s d →
    spells p.vocabulary ids text → edgeMatches p.vocabulary lower left →
    edgeMatches p.vocabulary upper right →
    spells b.L'' ids text ∧ edgeMatches b.L'' lower left ∧ edgeMatches b.L'' upper right

end DynApproxIdx.Main.NativeGoodGlobalDictionaryEmittedSemantics


