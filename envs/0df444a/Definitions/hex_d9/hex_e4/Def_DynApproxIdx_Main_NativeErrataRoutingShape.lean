-- Prove2me | Definitions.hex_d9.hex_e4.Def_DynApproxIdx_Main_NativeErrataRoutingShape
-- name    : DynApproxIdx_Main_NativeErrataRoutingShape
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:38:00.930221+00:00
-- url     : https://prove2.me/theorems/d9e4b811-fa49-5fad-b726-324e63150dc9
-- title:
--   Relate weighted tree recursion to physical routing addresses
-- statement:
--   The weighted recursive build defines a valid physical subtree at each job interval. Its stored size is eight words per bucket plus four words, and the two child images exactly follow the parent header.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Static errata terminal catalogs and weighted group routing.

import Definitions.hex_2f.hex_80.Def_DynApproxIdx_Main_NativeErrataRoutingNode

namespace DynApproxIdx.Main.NativeErrataRoutingShape
open WeightedGroups NativeErrataWeightSplit NativeErrataRoutingNode NativeErrataRouting

def segment (bs : List Item) (t : Task) := (bs.drop t.low).take t.count
def pivot (start : ℕ) (bs : List Item) (t : Task) :=
  let first:=prefixWeight start bs t.low
  let last:=prefixWeight start bs (t.low+t.count)
  first+(last-first)/2

def AtRank (start : ℕ) (bs : List Item) (t : Task) (i : ℕ) :=
  t.low ≤ i ∧ i < t.low+t.count ∧ prefixWeight start bs i ≤ pivot start bs t ∧ pivot start bs t < prefixWeight start bs (i+1)

inductive Shape (start : ℕ) (bs : List Item) : Task → Tree → Prop where
  | leaf (t : Task) : t.low ≤ bs.length → t.count=0 → Shape start bs t .empty
  | fork {t : Task} {l r : Tree} (i : ℕ) (hi : i < bs.length) : t.low+t.count ≤ bs.length →
      AtRank start bs t i → Shape start bs (t.left i) l → Shape start bs (t.right i) r → Shape start bs t (.node l bs[i] r)

def Spec := (∀ (start : ℕ) (bs : List Item) (t : Task) (fuel : ℕ),
    t.low+t.count ≤ bs.length → (∀ b∈bs,0 < b.2) → mass (segment bs t) < 2^fuel → Shape start bs t (build fuel (segment bs t))) ∧
  (∀ (start : ℕ) (bs : List Item) (t : Task) (tree : Tree),Shape start bs t tree →
    t.low+t.count ≤ bs.length ∧ contents tree=segment bs t ∧ words tree=8*t.count+4 ∧ (image t.node tree).length=words tree) ∧
  (∀ (start : ℕ) (bs : List Item) (t : Task) (i j : ℕ),AtRank start bs t i → AtRank start bs t j → i=j) ∧
  (∀ (start : ℕ) (bs : List Item) (t : Task) (i : ℕ) (hi : i < bs.length) (l r : Tree),
    AtRank start bs t i → Shape start bs (t.left i) l → Shape start bs (t.right i) r →
    image t.node (.node l bs[i] r)=t.header i bs[i].1++image (t.left i).node l++image (t.right i).node r ∧
      (t.left i).endAt=(t.right i).node ∧ (t.right i).endAt=t.endAt)
end DynApproxIdx.Main.NativeErrataRoutingShape


