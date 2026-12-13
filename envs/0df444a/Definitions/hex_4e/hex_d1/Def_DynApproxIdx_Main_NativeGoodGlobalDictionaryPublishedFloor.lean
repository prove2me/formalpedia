-- Prove2me | Definitions.hex_4e.hex_d1.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPublishedFloor
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryPublishedFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T06:46:22.482453+00:00
-- url     : https://prove2.me/theorems/4ed17040-c4bc-52cf-a9d5-bc8baff8278d
-- title:
--   The origin-aware edit publication preserves the global dictionary floor
-- statement:
--   Suppose the old global dictionary has all reachable records at addresses at least 160, and the old cursor is at least 160. The origin-aware publication contract guarantees every new record is at least 158 and every record below the old cursor is reused from the old dictionary. Therefore every reachable record in the newly published global dictionary remains at or above 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal persistent-memory invariant for Theorem 1.1.

import Definitions.hex_d1.hex_60.Def_DynApproxIdx_Main_NativeExecuteEditLayerOrigin

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryPublishedFloor
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin
open NativeNumericFormation NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open TemporarySideJournal RangeTree.RAM

/-- Origin-aware publication carries the safe record floor forward: low records are
reused from the old global dictionary, and all other published records lie beyond
the old cursor. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ : ℕ) (p : NativeExecuteEditLayer.Plan) (wo wn root : ℕ)
    (u v : DynBrooks.Config bits),
    160 ≤ p.current.top →
    (∀ i ∈ SignatureProvenance.optional
      ((SignatureArena.observe u).put 50 p.root) 50 p.dictionary, 160 ≤ i) →
    NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn root u v →
    ∀ i ∈ SignatureProvenance.optional
      ((SignatureArena.observe v).put 50 root)
      50 (pack p.middleTable (p.right.rows p.edges p.current.sides)).2, 160 ≤ i

end DynApproxIdx.Main.NativeGoodGlobalDictionaryPublishedFloor


