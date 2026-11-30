-- Prove2me | Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
-- name    : ErdosPaperI_SimpleGraphBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:44:04.419118+00:00
-- url     : https://prove2.me/theorems/ec21f104-f625-48ab-8388-1a16ee767703
-- title:
--   Simple Graph Bridge
-- statement:
--   Definitions and structural lemmas for Simple Graph Bridge, from Juan Pablo Traverso Gianini (jtraverso/erdos81-fractional-split-profiles; see pinned Apache-2.0 LICENSE and source headers)'s pinned Fractional triangle packings in split graphs (Erdos Problem 81, Paper I) and finite LP duality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace PaperI
open scoped BigOperators
open Classical Finset
structure SplitPartition {V : Type*} (G : SimpleGraph V) where
  clique : Set V
  independent : Set V
  isClique : G.IsClique clique
  isIndepSet : G.IsIndepSet independent
  disjoint : Disjoint clique independent
  cover : clique ∪ independent = Set.univ
def IsSplit {V : Type*} (G : SimpleGraph V) : Prop := Nonempty (SplitPartition G)
def edgesIn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ t
def IsFracTrianglePacking {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Finset V → ℝ) : Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset 3 with e ∈ edgesIn G t, w t ≤ 1
def IsFracTriangleCover {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : Sym2 V → ℝ) : Prop :=
  (∀ e, 0 ≤ y e) ∧ ∀ t ∈ G.cliqueFinset 3, 1 ≤ ∑ e ∈ edgesIn G t, y e
noncomputable def fracPackingNumber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sSup {s | ∃ w, IsFracTrianglePacking G w ∧ s = ∑ t ∈ G.cliqueFinset 3, w t}
noncomputable def fracCoverNumber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  sInf {s | ∃ y : Sym2 V → ℝ, IsFracTriangleCover G y ∧ s = ∑ e, y e}
section General
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
end General
section Model
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
abbrev Split.ofEquiv : Split where
  p := p
  ι := Fin m
  fι := inferInstance
  N v := Finset.univ.filter fun x => G.Adj (E (Sum.inr v)) (E (Sum.inl x))
def Split.ofEquiv.edgeMap : (Split.ofEquiv G E).Edge → Sym2 V
  | Sum.inl e => s(E (Sum.inl e.1.1), E (Sum.inl e.1.2))
  | Sum.inr e => s(E (Sum.inr e.1.1), E (Sum.inl e.1.2))
def Split.ofEquiv.triMap : (Split.ofEquiv G E).Triangle → Finset V
  | Sum.inl t => {E (Sum.inl t.1.1), E (Sum.inl t.1.2.1), E (Sum.inl t.1.2.2)}
  | Sum.inr t => {E (Sum.inr t.1.1), E (Sum.inl t.1.2.1), E (Sum.inl t.1.2.2)}
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
namespace Split.ofEquiv
end Split.ofEquiv
end Model
end PaperI


