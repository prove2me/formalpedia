-- Prove2me | Definitions.hex_a1.hex_cc.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryEditTransition
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryEditTransition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T06:51:13.391403+00:00
-- url     : https://prove2.me/theorems/a1cc3b30-74ad-51e6-9431-db0c05b9916a
-- title:
--   A completed edit installs the next global dictionary and preserves its floor
-- statement:
--   For an origin-aware published edit, the new global dictionary remains modeled by its extended vocabulary, is placed below the updated cursor, and retains the 160-cell record floor. Its root pointer is the root stored in the executor's header field, so the resulting memory state can seed the next edit compiler plan.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent dictionary invariant used in the proof of Theorem 1.1.

import Definitions.hex_4e.hex_d1.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPublishedFloor

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryEditTransition
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeGoodGlobalDictionaryPublishedFloor
open NativeNumericFormation NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open TemporarySideJournal RangeTree.RAM

/-- A completed edit publishes a new, modeled global name dictionary at the header root,
and the safe-record floor is preserved for the next compiler layer. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ : ℕ) (p : NativeExecuteEditLayer.Plan)
    (wo wn root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : DynBrooks.Config bits),
    160 ≤ p.current.top →
    p.root = (SignatureArena.observe u).mem (FixedScaleController.header + 9) →
    (∀ i ∈ SignatureProvenance.optional
      ((SignatureArena.observe u).put 50 p.root) 50 p.dictionary, 160 ≤ i) →
    NativeExecuteEditLayer.Emitted p (p.relay so sn L' L'') wo wn root u v →
    NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn root u v →
    (v.mem (NativePatchWindowCommit.rootField)).toNat = root ∧
    NumericParsePass.models
      (pack p.middleTable (p.right.rows p.edges p.current.sides)).2 L'' ∧
    SignatureArena.optionPlaced p.radix (RangeTree.RAM.cap σ)
      (p.current.top + wo + wn) (SignatureArena.observe v)
      (FixedScaleController.header + 9)
      (pack p.middleTable (p.right.rows p.edges p.current.sides)).2 ∧
    (∀ i ∈ SignatureProvenance.optional (SignatureArena.observe v)
      (FixedScaleController.header + 9)
      (pack p.middleTable (p.right.rows p.edges p.current.sides)).2, 160 ≤ i)

end DynApproxIdx.Main.NativeGoodGlobalDictionaryEditTransition


