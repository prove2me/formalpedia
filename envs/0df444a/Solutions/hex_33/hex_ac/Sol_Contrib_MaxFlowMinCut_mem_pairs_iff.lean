-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.mem_pairs_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:52.746153+00:00
-- url     : https://prove2.me/submissions/63525d44-8518-48b4-bc0a-efdfbf4c8c9b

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
omit [Fintype N]
namespace Contrib.MaxFlowMinCut
theorem _root_.solution (l : List N) {u v : N} :
    (u, v) ∈ pairs l ↔ (u, v) ∈ l.zip l.tail := by
  unfold pairs
  rw [List.mem_toFinset]
end Contrib.MaxFlowMinCut
