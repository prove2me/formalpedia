-- Prove2me | Definitions.hex_15.hex_7d.Def_DynApproxIdx_Main_NativeSideVisitComposition
-- name    : DynApproxIdx_Main_NativeSideVisitComposition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:47:44.403299+00:00
-- url     : https://prove2.me/theorems/157de1ad-1440-5597-9ebe-78e33ee8c077
-- title:
--   Compose chronological partition visits over consecutive lists of identifiers
-- statement:
--   The concatenated visit has the final cache and cursor of the second visit, with the two journals appended in order. Cached choices survive, other identifiers retain their entries, and at most two addresses are added per request.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Journaled random partition preparation for two-fringe substring recompression.

import Definitions.hex_3a.hex_c8.Def_DynApproxIdx_Main_NativeSerializedSideFrame

namespace DynApproxIdx.Main.NativeSideVisitComposition
open DynBrooks TemporarySideJournal NativeLazyParseSide NativeAllQuerySides

def Spec := ∀ (w : ℕ) (p : Planes) (perm temp : Cache) (ω : ℕ→BitVec w) (coin : ℕ) (xs : List ℕ),
  let first:=visit p perm ω xs temp coin
  (∀ ys,
    let last:=visit p perm ω ys first.cache first.coins
    visit p perm ω (xs++ys) temp coin=⟨last.cache,last.coins,first.log++last.log⟩) ∧
  (∀i b,(perm i).or (temp i)=some b → (perm i).or (first.cache i)=some b) ∧
  (∀i,i∉xs → first.cache i=temp i) ∧
  first.log.length≤2*xs.length ∧
  ∀addr∈first.log,∃i∈xs,addr=p.querySide+i ∨ addr=p.queryFlag+i
end DynApproxIdx.Main.NativeSideVisitComposition


