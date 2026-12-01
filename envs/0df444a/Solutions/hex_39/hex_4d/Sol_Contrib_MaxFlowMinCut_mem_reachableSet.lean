-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.mem_reachableSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:22:47.479407+00:00
-- url     : https://prove2.me/submissions/37db1097-6d54-499b-86e4-d5113914f5f9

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
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut

set_option autoImplicit true
@[expose] public section
public section
open Contrib Contrib.MaxFlowMinCut
open Finset
variable {N : Type*} [Fintype N] [DecidableEq N]
open scoped Classical
namespace Contrib.MaxFlowMinCut
theorem _root_.solution {Net : Network N} (F : Flow Net) (v : N) :
    v ∈ reachableSet F ↔ Reaches Net F v := by
  unfold reachableSet; rw [Set.mem_toFinset]; rfl
end Contrib.MaxFlowMinCut
