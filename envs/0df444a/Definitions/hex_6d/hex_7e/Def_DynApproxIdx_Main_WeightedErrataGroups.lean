-- Prove2me | Definitions.hex_6d.hex_7e.Def_DynApproxIdx_Main_WeightedErrataGroups
-- name    : DynApproxIdx_Main_WeightedErrataGroups
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:51:08.470209+00:00
-- url     : https://prove2.me/theorems/6d7e836b-a2b2-5caa-8b16-2b6b8bd7afc5
-- title:
--   Weighted median hierarchy for ordered errata groups
-- statement:
--   A positive-weight ordered list is organized in a ternary hierarchy about weighted median entries. The original items occur in order and each item of weight w at depth d satisfies w times two to the d at most the total weight. For every position the prefix preceding it is returned as at most 2d+1 ordered groups for some d with the same weight bound, and flattening these groups gives the exact prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2. Cole, Gottlieb and Lewenstein, STOC 2004, Section 3 (weighted group hierarchy).

import Mathlib

namespace DynApproxIdx.Main.WeightedGroups

/-- Each item consists of an identifier and its positive leaf weight. -/
abbrev Item := ℕ × ℕ
def mass (a : List Item) := (a.map Prod.snd).sum

/-- Separate the item containing zero-based weight position q. -/
def split : List Item → ℕ → List Item × Option Item × List Item
  | [],_ => ([],none,[])
  | i::is,q => if q < i.2 then ([],some i,is) else
    let (a,t,b) := split is (q-i.2)
    (i::a,t,b)

inductive Tree where
  | empty
  | node (left : Tree) (middle : Item) (right : Tree)

def contents : Tree → List Item
  | .empty => []
  | .node a t b => contents a ++ [t] ++ contents b

/-- Truncate at a supplied depth; the proof uses the full logarithmic depth. -/
def build : ℕ → List Item → Tree
  | 0,_ => .empty
  | f+1,items => match split items (mass items/2) with
    | (_,none,_) => .empty
    | (a,some t,b) => .node (build f a) t (build f b)

/-- Depth of each original item. The middle item of each group is charged at that level. -/
def depths : Tree → List (Item × ℕ)
  | .empty => []
  | .node a t b =>
    (depths a).map (fun z => (z.1,z.2+1)) ++ [(t,0)] ++ (depths b).map (fun z => (z.1,z.2+1))

/-- Cover all items strictly preceding the given position in their original order.
A subtree contributes a single group, and a middle item is itself a singleton group. -/
def before : Tree → ℕ → List (List Item)
  | .empty,_ => []
  | .node a t b,i =>
    if i < (contents a).length then before a i
    else if i = (contents a).length then [contents a]
    else [contents a,[t]] ++ before b (i-(contents a).length-1)

end DynApproxIdx.Main.WeightedGroups


