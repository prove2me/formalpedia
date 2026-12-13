-- Prove2me | Definitions.hex_d1.hex_f0.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryScheduleImage
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryScheduleImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:37:16.234249+00:00
-- url     : https://prove2.me/theorems/d1f0d265-dc2b-54fd-ab78-bbacd2bc2994
-- title:
--   The global dictionary and its physical placement, source floor, and old parse meanings stay aligned through every scheduled layer
-- statement:
--   If the first plan is seeded with a placed, modeled global table and all scheduled transitions publish the next plan's exact table and vocabulary, then every plan retains the global table placement, model, reachable-record floor, and prior token and boundary semantics.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent global name table invariant through the multi-level edit schedule in Theorem 1.1.

import Definitions.hex_c9.hex_b2.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryExactPlanTransition
import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair
import Definitions.hex_6a.hex_d4.Def_DynApproxIdx_Main_NativePatchEmission

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryScheduleImage
open NativeGoodGlobalDictionaryImage NativeGoodGlobalDictionaryExactPlanTransition
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativePatchRelay NativeFinishEditPatch
open NativePatchWindowCommit NativePatchWindowLoad NumericParsePass NativeRunBoundaries NativePatchEmission
open FixedScaleController SignatureProvenance SignatureArena RangeTree.RAM

/-- The placed global dictionary, source floor, vocabulary model, and old window meanings are
maintained through every emitted layer, once consecutive compiler plans are linked to outputs. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ H : ℕ) (p : ℕ → Plan) (wo wn root so sn : ℕ → ℕ)
    (L' L'' : ℕ → List ParseSymbol) (s : ℕ → DynBrooks.Config bits)
    (ids : List ℕ) (text : List ParseSymbol) (lower upper : Edge)
    (left right : Option FragmentRow),
    1 ≤ H →
    Holds σ (p 0).radix (p 0).current.top (SignatureArena.observe (s 0)) →
    optionPlaced (p 0).radix (RangeTree.RAM.cap σ) (p 0).current.top
      (SignatureArena.observe (s 0)) (header + 9) (p 0).dictionary ∧
    models (p 0).dictionary (p 0).vocabulary ∧
    (∀ i ∈ SignatureProvenance.optional (SignatureArena.observe (s 0)) (header + 9) (p 0).dictionary,
      160 ≤ i) ∧
    spells (p 0).vocabulary ids text ∧ edgeMatches (p 0).vocabulary lower left ∧
      edgeMatches (p 0).vocabulary upper right →
    (∀ j, j + 1 < H →
      Emitted (p j) ((p j).relay (so j) (sn j) (L' j) (L'' j)) (wo j) (wn j) (root j) (s j) (s (j + 1)) ∧
      PublishedDictionary σ (p j) (wo j) (wn j) (root j) (s j) (s (j + 1)) ∧
      (p j).root = (SignatureArena.observe (s j)).mem (header + 9) ∧
      (p (j + 1)).dictionary = (pack ((p j).relay (so j) (sn j) (L' j) (L'' j)).newTable
        ((p j).relay (so j) (sn j) (L' j) (L'' j)).newRows).2 ∧
      (p (j + 1)).vocabulary = L'' j ∧
      (p (j + 1)).radix = (p j).radix ∧
      (p (j + 1)).current.top = (p j).current.top + wo j + wn j) →
    ∀ j, j < H →
      Holds σ (p j).radix (p j).current.top (SignatureArena.observe (s j)) ∧
      optionPlaced (p j).radix (RangeTree.RAM.cap σ) (p j).current.top
        (SignatureArena.observe (s j)) (header + 9) (p j).dictionary ∧
      models (p j).dictionary (p j).vocabulary ∧
      (∀ i ∈ SignatureProvenance.optional (SignatureArena.observe (s j)) (header + 9) (p j).dictionary,
        160 ≤ i) ∧
      spells (p j).vocabulary ids text ∧ edgeMatches (p j).vocabulary lower left ∧
        edgeMatches (p j).vocabulary upper right

end DynApproxIdx.Main.NativeGoodGlobalDictionaryScheduleImage


