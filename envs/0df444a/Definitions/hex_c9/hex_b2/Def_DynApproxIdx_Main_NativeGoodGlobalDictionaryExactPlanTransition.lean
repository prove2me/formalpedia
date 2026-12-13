-- Prove2me | Definitions.hex_c9.hex_b2.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryExactPlanTransition
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryExactPlanTransition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:34:11.233505+00:00
-- url     : https://prove2.me/theorems/c9b2c26b-8b76-5e5b-a0d7-c57752bd1513
-- title:
--   The edit transition exposes its exact successor table placement and floor as the next plan's input
-- statement:
--   A completed edit not only preserves the abstract global dictionary image but also proves that the exact packed table and vocabulary selected by the successor plan are placed at the header root, modeled, and have all reachable records above the safe floor. The old token and boundary semantics continue as well.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Successor dictionary invariant for the multi-level edit schedule in Theorem 1.1.

import Definitions.hex_c2.hex_a4.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPlanTransition

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryExactPlanTransition
open NativeGoodGlobalDictionaryPlanTransition NativeGoodGlobalDictionaryImage
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativePatchWindowCommit
open NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission
open FixedScaleController SignatureProvenance SignatureArena RangeTree.RAM

/-- The layer transition exposes the exact placed/floored successor table as well as the
abstract global-image invariant, so it can be used directly as the next layer's input. -/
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
    next.dictionary = (pack p.middleTable (p.right.rows p.edges p.current.sides)).2 →
    next.vocabulary = L'' →
    spells p.vocabulary ids text → edgeMatches p.vocabulary lower left →
    edgeMatches p.vocabulary upper right →
    Holds σ p.radix (p.current.top + wo + wn) (SignatureArena.observe v) ∧
    optionPlaced p.radix (RangeTree.RAM.cap σ) (p.current.top + wo + wn)
      (SignatureArena.observe v) (header + 9) next.dictionary ∧
    models next.dictionary next.vocabulary ∧
    (∀ i ∈ SignatureProvenance.optional (SignatureArena.observe v) (header + 9) next.dictionary,
      160 ≤ i) ∧
    spells next.vocabulary ids text ∧ edgeMatches next.vocabulary lower left ∧
      edgeMatches next.vocabulary upper right

end DynApproxIdx.Main.NativeGoodGlobalDictionaryExactPlanTransition


