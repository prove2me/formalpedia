-- Prove2me | Definitions.hex_31.hex_4c.Def_NBCGraph
-- name    : NBCGraph
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:15:54.075534+00:00
-- url     : https://prove2.me/theorems/314cbc91-5577-51dc-870a-12a7e46f3b3d
-- title:
--   NBCGraph
-- statement:
--   Definitions and structural lemmas for NBCGraph, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit true
namespace HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def graphEdgeFinset (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ G.edgeSet)
def cycleEdgeFinset {G : SimpleGraph V} {v : V} (c : G.Walk v v) : Finset (Sym2 V) :=
  c.edges.toFinset
def IsGraphCycle (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ C = cycleEdgeFinset c
variable [LinearOrder (Sym2 V)]
def graphEdgeLE (a b : Sym2 V) : Prop :=
  @LE.le (Sym2 V)
    ((inferInstance : LinearOrder (Sym2 V)).toPartialOrder.toPreorder.toLE) a b
def graphEdgeLT (a b : Sym2 V) : Prop :=
  @LT.lt (Sym2 V)
    ((inferInstance : LinearOrder (Sym2 V)).toPartialOrder.toPreorder.toLT) a b
def IsGraphBrokenCircuit (G : SimpleGraph V) (B : Finset (Sym2 V)) : Prop :=
  ∃ (C : Finset (Sym2 V)) (e : Sym2 V),
    IsGraphCycle G C ∧ e ∈ C ∧ (∀ f ∈ C, graphEdgeLE f e) ∧ B = C.erase e
def IsGraphNBCandidate (G : SimpleGraph V) (A : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ (C : Finset (Sym2 V)),
    IsGraphCycle G C ∧
    e ∈ C ∧
    (∀ f ∈ C, graphEdgeLE f e) ∧
    ((C.erase e : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ (A : Set (Sym2 V))
def IsGraphSpanning (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Reachable = G.Reachable
def IsGraphNBCBad (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  ∃ e, IsGraphNBCandidate G A e
noncomputable def graphSpanningSubsets (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (graphEdgeFinset G).powerset.filter (IsGraphSpanning G)
noncomputable def graphNBCSpanningSubsets (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (graphSpanningSubsets G).filter (fun A => ¬IsGraphNBCBad G A)
end HsVirial


