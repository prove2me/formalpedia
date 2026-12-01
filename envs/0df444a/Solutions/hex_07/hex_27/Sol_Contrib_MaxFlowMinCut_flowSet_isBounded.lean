-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.flowSet_isBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:35.772294+00:00
-- url     : https://prove2.me/submissions/32e8189c-f346-4370-9806-c2322575918f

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
namespace Contrib.MaxFlowMinCut
theorem _root_.solution (Net : Network N) : Bornology.IsBounded (FlowSet Net) := by
  -- every coordinate is pinned in [-cap v u, cap u v]; bound by the max capacity
  obtain ⟨M, hM⟩ := (Set.finite_range (fun p : N × N => Net.cap p.1 p.2)).bddAbove
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M ⊔ 0, ?_⟩
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg (le_sup_right)]
  intro u
  rw [pi_norm_le_iff_of_nonneg (le_sup_right)]
  intro v
  rw [Real.norm_eq_abs, abs_le]
  have hup : g u v ≤ Net.cap u v := hg.2.1 u v
  have hlo : - g u v = g v u := (hg.1 u v).symm ▸ (neg_neg _)
  have hup2 : g v u ≤ Net.cap v u := hg.2.1 v u
  have hMuv : Net.cap u v ≤ M := hM ⟨(u, v), rfl⟩
  have hMvu : Net.cap v u ≤ M := hM ⟨(v, u), rfl⟩
  constructor
  · have : - g u v ≤ M := by rw [hlo]; linarith
    linarith [le_sup_left (a := M) (b := (0:ℝ))]
  · linarith [le_sup_left (a := M) (b := (0:ℝ))]
end Contrib.MaxFlowMinCut
