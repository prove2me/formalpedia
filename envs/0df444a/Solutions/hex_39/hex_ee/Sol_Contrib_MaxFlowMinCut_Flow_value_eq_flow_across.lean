-- Prove2me | solution 1 for Contrib.MaxFlowMinCut.Flow.value_eq_flow_across
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:22:49.048632+00:00
-- url     : https://prove2.me/submissions/9db032ce-8c71-4c28-9312-fc55fd45495a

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
namespace Flow
theorem _root_.solution {Net : Network N} (F : Flow Net) (C : Cut Net) :
    F.value = ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), F.f u v := by
  -- Σ_{u∈S} Σ_{v∈univ} f u v  =  value (only s contributes; internal nodes conserved, t∉S)
  have hfull : ∑ u ∈ C.S, ∑ v, F.f u v = F.value := by
    rw [Finset.sum_eq_single Net.s]
    · rfl
    · intro u huS hune
      exact F.conserved u hune (by rintro rfl; exact C.ht huS)
    · intro h; exact absurd C.hs h
  -- split the inner full sum over v into v∈S and v∉S
  have hsplit : ∀ u, ∑ v, F.f u v
      = (∑ v ∈ C.S, F.f u v) + ∑ v ∈ (Finset.univ \ C.S), F.f u v := by
    intro u
    rw [← Finset.sum_add_sum_compl C.S (F.f u), Finset.compl_eq_univ_sdiff]
  -- the S×S block vanishes by skew symmetry: D = -D ⇒ D = 0
  have hdiag : ∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v = 0 := by
    have e1 : ∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v
            = ∑ u ∈ C.S, ∑ v ∈ C.S, (- F.f v u) := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      exact F.skew u v
    have e2 : ∑ u ∈ C.S, ∑ v ∈ C.S, (- F.f v u)
            = - ∑ u ∈ C.S, ∑ v ∈ C.S, F.f v u := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_neg_distrib]
    have e3 : ∑ u ∈ C.S, ∑ v ∈ C.S, F.f v u
            = ∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v := Finset.sum_comm
    linarith [e1, e2, e3]
  calc F.value = ∑ u ∈ C.S, ∑ v, F.f u v := hfull.symm
    _ = ∑ u ∈ C.S, ((∑ v ∈ C.S, F.f u v) + ∑ v ∈ (Finset.univ \ C.S), F.f u v) := by
          apply Finset.sum_congr rfl; intro u _; rw [hsplit u]
    _ = (∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v)
          + ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), F.f u v := by rw [Finset.sum_add_distrib]
    _ = ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), F.f u v := by rw [hdiag]; ring
end Flow
end Contrib.MaxFlowMinCut
