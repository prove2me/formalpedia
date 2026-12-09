-- Prove2me | Definitions.hex_60.hex_5c.Def_DynApproxIdx_Main_MeasuredSequenceRelabelling
-- name    : DynApproxIdx_Main_MeasuredSequenceRelabelling
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:31:22.790718+00:00
-- url     : https://prove2.me/theorems/605c268a-f601-55ef-9977-1e3836bf32ad
-- title:
--   Contents- and shape-preserving relabelling of persistent measured trees
-- statement:
--   The same physical balanced tree can carry a second, independent measure over relabelled leaf data. Recomputing those measures preserves all heights, counts, ordered contents and balance proofs. Joining, splitting at any rank, and replacing any interval commute with the correspondence exactly, including their charged spine and split work. The correspondence is unchanged by extending the leaf decoder away from the symbols actually present.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, maintaining several physical measurements on shared sequence topology.

import Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence

namespace DynApproxIdx.Main.MeasuredSequenceRelabelling
open MeasuredSequence
variable {α β γ δ : Type}

/-- Retain all child edges, heights and population words. Compute the new
payload and measure independently at every physical node of the same tree. -/
def tree (o : Ops γ δ) (f : α→γ) : Tree α β → Tree γ δ
  | .leaf x _ => tip o (f x)
  | .two h n _ a b => let l:=tree o f a; let r:=tree o f b; .two h n (o.combine l.measure r.measure) l r
  | .three h n _ a b c =>
    let l:=tree o f a; let m:=tree o f b; let r:=tree o f c
    .three h n (o.combine (o.combine l.measure m.measure) r.measure) l m r

def many (o : Ops γ δ) (f : α→γ) : Pack α β → Pack γ δ
  | .one a => .one (tree o f a)
  | .two a b => .two (tree o f a) (tree o f b)
def seq (o : Ops γ δ) (f : α→γ) (x : Seq α β) := x.map (tree o f)
def both (o : Ops γ δ) (f : α→γ) (x : Seq α β × Seq α β) := (seq o f x.1,seq o f x.2)
end DynApproxIdx.Main.MeasuredSequenceRelabelling


