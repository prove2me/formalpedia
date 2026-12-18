-- Prove2me | Definitions.hex_53.hex_32.Def_P06_SourceBackdoorSearchModel
-- name    : P06_SourceBackdoorSearchModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:42:58.714731+00:00
-- url     : https://prove2.me/theorems/5332104d-df44-5902-b4da-c90cbc931809
-- title:
--   Finite source-conflict hypergraph and four-way search tree
-- statement:
--   Construct the finite triple-conflict hypergraph of a source-indexed CNF and a search tree that branches on a vertex of one remaining hyperedge. The underlying source-preserving residual semantics is imported from the public backdoor model.
-- source:
--   P06 research archive, strong two-occurrence backdoors with source-preserving semantics; explicit bounded-search refinement; no originality claim.

import Definitions.hex_53.hex_2a.Def_P06_SourceBackdoorModel

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace RankFourSearch

abbrev Hypergraph (α : Type) := Finset (Finset α)

def hits {α : Type} [DecidableEq α] (B : Finset α) (H : Hypergraph α) : Prop :=
  ∀ E ∈ H, ∃ v ∈ E, v ∈ B

def avoidsVertex {α : Type} [DecidableEq α]
    (H : Hypergraph α) (v : α) : Hypergraph α :=
  H.filter fun E => v ∉ E

def rankAtMostFour {α : Type} (H : Hypergraph α) : Prop :=
  ∀ E ∈ H, E.card ≤ 4

inductive SearchTree (α : Type) where
  | leaf : Bool → SearchTree α
  | branch (edge : Finset α) : ({v // v ∈ edge} → SearchTree α) → SearchTree α

def accepts {α : Type} : SearchTree α → Prop
  | .leaf b => b = true
  | .branch _ children => ∃ v, accepts (children v)

def nodesAtDepth {α : Type} : SearchTree α → Nat → Nat
  | _, 0 => 1
  | .leaf _, _ + 1 => 0
  | .branch E children, d + 1 =>
      ∑ v ∈ E.attach, nodesAtDepth (children v) d

def rankFourTree {α : Type} : SearchTree α → Prop
  | .leaf _ => True
  | .branch E children => E.card ≤ 4 ∧ ∀ v, rankFourTree (children v)

def nodeBound (k : Nat) : Nat := ∑ i ∈ Finset.range (k + 1), 4 ^ i

noncomputable def chosenEdge {α : Type} [DecidableEq α]
    (H : Hypergraph α) (hH : H ≠ ∅) : Finset α :=
  Classical.choose (Finset.nonempty_iff_ne_empty.mpr hH)

noncomputable def buildSearchTree {α : Type} [DecidableEq α] :
    Nat → Hypergraph α → SearchTree α
  | 0, H => .leaf (decide (H = ∅))
  | k + 1, H =>
      if hH : H = ∅ then .leaf true
      else
        let E := chosenEdge H hH
        .branch E fun v => buildSearchTree k (avoidsVertex H v.1)

end RankFourSearch

namespace SourcePreserving

abbrev SourceTriple (α : Type) (n : Nat) :=
  α × (Fin n × (Fin n × Fin n))

def sourceTripleValid {α : Type} [DecidableEq α] {n : Nat}
    (C : Fin n → Finset (Literal α)) (t : SourceTriple α n) : Prop :=
  t.2.1 ≠ t.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.2 ∧
    containsVariable t.1 (C t.2.1) ∧
    containsVariable t.1 (C t.2.2.1) ∧
    containsVariable t.1 (C t.2.2.2)

noncomputable def sourceEdgeFamily {α : Type} [Fintype α] [DecidableEq α]
    {n : Nat} (C : Fin n → Finset (Literal α)) : Finset (Finset α) := by
  classical
  exact (Finset.univ.filter (sourceTripleValid C)).image fun t =>
    sourceEdge t.1 (C t.2.1 ∪ C t.2.2.1 ∪ C t.2.2.2)


end SourcePreserving


