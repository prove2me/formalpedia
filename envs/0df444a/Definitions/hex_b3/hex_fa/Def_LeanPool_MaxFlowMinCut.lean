-- Prove2me | Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
-- name    : LeanPool_MaxFlowMinCut
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:22:19.825432+00:00
-- url     : https://prove2.me/theorems/b3faec4d-0276-5168-b4bc-301a5a325fc4
-- title:
--   Max Flow Min Cut
-- statement:
--   Definitions and structural lemmas for Max Flow Min Cut, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/MaxFlowMinCut.lean

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Bounded
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Contrib.MaxFlowMinCut
section NodupChain
open List
end NodupChain
section PathBalance
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
def pairs (l : List N) : Finset (N × N) := (l.zip l.tail).toFinset
def POut (l : List N) (u : N) : Prop := ∃ i : ℕ, i + 1 < l.length ∧ l[i]? = some u
def PIn (l : List N) (u : N) : Prop := ∃ i : ℕ, i + 1 < l.length ∧ l[i + 1]? = some u
instance (l : List N) (u : N) : Decidable (POut l u) :=
  decidable_of_iff (∃ i ∈ Finset.range l.length, i + 1 < l.length ∧ l[i]? = some u) (by
    unfold POut; simp only [Finset.mem_range]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h1, h2⟩ => ⟨i, by omega, h1, h2⟩⟩)
instance (l : List N) (u : N) : Decidable (PIn l u) :=
  decidable_of_iff (∃ i ∈ Finset.range l.length, i + 1 < l.length ∧ l[i + 1]? = some u) (by
    unfold PIn; simp only [Finset.mem_range]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h1, h2⟩ => ⟨i, by omega, h1, h2⟩⟩)
end PathBalance
section Network
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
structure Network (N : Type*) [Fintype N] [DecidableEq N] where
  /-- The capacity assigned to each ordered pair of vertices. -/
  cap : N → N → ℝ
  capNonneg : ∀ u v, 0 ≤ cap u v
  /-- The source vertex. -/
  s : N
  /-- The sink vertex. -/
  t : N
  st : s ≠ t
structure Flow (Net : Network N) where
  /-- The signed flow on each ordered pair of vertices. -/
  f : N → N → ℝ
  skew : ∀ u v, f u v = - f v u
  capacitated : ∀ u v, f u v ≤ Net.cap u v
  conserved : ∀ u, u ≠ Net.s → u ≠ Net.t → ∑ v, f u v = 0
def Flow.value {Net : Network N} (F : Flow Net) : ℝ := ∑ v, F.f Net.s v
structure Cut (Net : Network N) where
  /-- The source side of the cut. -/
  S : Finset N
  hs : Net.s ∈ S
  ht : Net.t ∉ S
def Cut.capacity {Net : Network N} (C : Cut Net) : ℝ :=
  ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), Net.cap u v
def ResStep (Net : Network N) (F : Flow Net) (u v : N) : Prop :=
  0 < Net.cap u v - F.f u v
def Reaches (Net : Network N) (F : Flow Net) (v : N) : Prop :=
  Relation.ReflTransGen (ResStep Net F) Net.s v
open scoped Classical in
/-- The set of nodes reachable from `s` in the residual graph. -/
noncomputable def reachableSet {Net : Network N} (F : Flow Net) : Finset N :=
  {v | Reaches Net F v}.toFinset
def FlowSet (Net : Network N) : Set (N → N → ℝ) :=
  {g | (∀ u v, g u v = - g v u) ∧ (∀ u v, g u v ≤ Net.cap u v) ∧
       (∀ u, u ≠ Net.s → u ≠ Net.t → ∑ v, g u v = 0)}
end Network
end Contrib.MaxFlowMinCut


