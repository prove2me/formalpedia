-- Prove2me | Definitions.hex_9d.hex_41.Def_DynApproxIdx_Main_ErrataGroupRouting
-- name    : DynApproxIdx_Main_ErrataGroupRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:59:00.198845+00:00
-- url     : https://prove2.me/theorems/9d41617b-9c59-5128-861b-6409ed086a5e
-- title:
--   Static group handles and two-sided comparison routing
-- statement:
--   An actual comparison search in the weighted hierarchy partitions every sorted group key below, equal to or above an arbitrary query, including missing keys. Its output consists of subtree handles and singletons, at most two per comparison. For a successfully located middle item of weight w, w times two to the number of comparisons is at most twice the total weight. The logarithmic comparison bound also holds when the key is absent.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, Section 3 (weighted group queries).

import Definitions.hex_6d.hex_7e.Def_DynApproxIdx_Main_WeightedErrataGroups

namespace DynApproxIdx.Main.GroupRouting
open WeightedGroups
inductive Piece
  | sub (tree : Tree)
  | one (item : Item)

def members : Piece → List Item
  | .sub t => contents t
  | .one x => [x]

structure Route where
  lower : List Piece
  equal : Option Item
  upper : List Piece
  steps : ℕ

/-- A comparison emits at most two whole groups. Keys and positive weights are
stored at the middle item. The lists of handles are ordered for later dictionary lookups. -/
def route (q : ℕ) : Tree → Route
  | .empty => ⟨[],none,[],0⟩
  | .node a t b =>
    if q < t.1 then
      let g := route q a
      ⟨g.lower,g.equal,g.upper++[.one t,.sub b],g.steps+1⟩
    else if t.1 < q then
      let g := route q b
      ⟨[.sub a,.one t]++g.lower,g.equal,g.upper,g.steps+1⟩
    else ⟨[.sub a],some t,[.sub b],1⟩

end DynApproxIdx.Main.GroupRouting


