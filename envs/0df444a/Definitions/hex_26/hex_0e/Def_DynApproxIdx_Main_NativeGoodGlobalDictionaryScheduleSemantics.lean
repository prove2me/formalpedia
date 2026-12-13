-- Prove2me | Definitions.hex_26.hex_0e.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryScheduleSemantics
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryScheduleSemantics
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:27:19.541575+00:00
-- url     : https://prove2.me/theorems/260e1879-3059-5396-b84c-92b34cd7203c
-- title:
--   The global dictionary and old parse meanings stay aligned through all levels of the edit schedule
-- statement:
--   Suppose the first compiler plan has a modeled global dictionary and valid old token and boundary semantics. If every scheduled layer publishes a new dictionary and the following plan is seeded with that table and its extended vocabulary, then every plan in the schedule has a modeled dictionary and retains those old meanings.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Global vocabulary continuity through the multi-level edit schedule in Theorem 1.1.

import Definitions.hex_ec.hex_4b.Def_DynApproxIdx_Main_NativeGoodGlobalDictionarySuccessorPlan

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryScheduleSemantics
open NativeExecuteEditLayer NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission

/-- Across a complete level schedule, each successor plan starts from the preceding layer's
published global dictionary and keeps both its model and all already-established window meanings. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (H : ℕ) (p : ℕ → Plan) (b : ℕ → RelayData)
    (wo wn root : ℕ → ℕ) (s d : ℕ → DynBrooks.Config bits)
    (ids : List ℕ) (text : List ParseSymbol) (lower upper : Edge)
    (left right : Option FragmentRow),
    1 ≤ H →
    models (p 0).dictionary (p 0).vocabulary ∧
      spells (p 0).vocabulary ids text ∧
      edgeMatches (p 0).vocabulary lower left ∧ edgeMatches (p 0).vocabulary upper right →
    (∀ j, j + 1 < H →
      Emitted (p j) (b j) (wo j) (wn j) (root j) (s j) (d j) ∧
      (p (j + 1)).dictionary = (pack (b j).newTable (b j).newRows).2 ∧
      (p (j + 1)).vocabulary = (b j).L'') →
    ∀ j, j < H →
      models (p j).dictionary (p j).vocabulary ∧
      spells (p j).vocabulary ids text ∧
      edgeMatches (p j).vocabulary lower left ∧ edgeMatches (p j).vocabulary upper right

end DynApproxIdx.Main.NativeGoodGlobalDictionaryScheduleSemantics


