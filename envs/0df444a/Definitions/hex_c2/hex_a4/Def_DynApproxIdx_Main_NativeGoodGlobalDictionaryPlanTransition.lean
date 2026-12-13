-- Prove2me | Definitions.hex_c2.hex_a4.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPlanTransition
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryPlanTransition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:29:36.409954+00:00
-- url     : https://prove2.me/theorems/c2a4c6f8-1c7c-5c64-9390-7e610e4796a8
-- title:
--   An emitted edit simultaneously preserves the placed global dictionary invariant and seeds valid semantics for the successor plan
-- statement:
--   Given the current global dictionary's placement, model, and safe-record floor, a completed origin-aware edit preserves that invariant at the advanced cursor. If the next plan uses the just-published packed table and final vocabulary, it also starts modeled and retains old token and boundary semantics.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent global name dictionary transition in Theorem 1.1.

import Definitions.hex_26.hex_0e.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryScheduleSemantics
import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryPlanTransition
open NativeGoodGlobalDictionaryImage NativeGoodGlobalDictionarySuccessorPlan
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativePatchWindowCommit
open NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission
open FixedScaleController SignatureProvenance SignatureArena RangeTree.RAM

/-- One actual origin-aware edit advances the persistent global dictionary and seeds the next
compiler plan with the model and old parse meanings carried by that publication. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ : ℕ) (p next : Plan) (wo wn root so sn : ℕ)
    (L' L'' : List ParseSymbol) (u v : DynBrooks.Config bits)
    (ids : List ℕ) (text : List ParseSymbol) (lower upper : Edge)
    (left right : Option FragmentRow),
    Holds σ p.radix p.current.top (SignatureArena.observe u) →
    optionPlaced p.radix (RangeTree.RAM.cap σ) p.current.top
      (SignatureArena.observe u) (header + 9) p.dictionary ∧
    models p.dictionary p.vocabulary ∧
    (∀ i ∈ SignatureProvenance.optional (SignatureArena.observe u) (header + 9) p.dictionary,
      160 ≤ i) →
    p.root = (SignatureArena.observe u).mem (header + 9) →
    Emitted p (p.relay so sn L' L'') wo wn root u v →
    PublishedDictionary σ p wo wn root u v →
    next.dictionary = (pack ((p.relay so sn L' L'').newTable)
      ((p.relay so sn L' L'').newRows)).2 →
    next.vocabulary = L'' →
    spells p.vocabulary ids text → edgeMatches p.vocabulary lower left →
    edgeMatches p.vocabulary upper right →
    Holds σ p.radix (p.current.top + wo + wn) (SignatureArena.observe v) ∧
    models next.dictionary next.vocabulary ∧ spells next.vocabulary ids text ∧
      edgeMatches next.vocabulary lower left ∧ edgeMatches next.vocabulary upper right

end DynApproxIdx.Main.NativeGoodGlobalDictionaryPlanTransition


