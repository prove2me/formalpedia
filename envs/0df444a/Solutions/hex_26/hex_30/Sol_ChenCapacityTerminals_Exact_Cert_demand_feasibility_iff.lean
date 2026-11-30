-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cert.demand_feasibility_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:28:02.618634+00:00
-- url     : https://prove2.me/submissions/63f7e2a0-0490-443b-ab5a-89fa116a8901

import Theorems.hex_4e.hex_f6.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility

set_option autoImplicit false

open Finset FlowsNetworks.MaxFlow

theorem solution {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (w : N → ℝ) (hw : ∀ v, 0 ≤ w v) :
    -- every source-free set can be supplied through its entering arcs ...
    (∀ X : Finset N, Disjoint X Src → X.sum w ≤ arcSum G G.cap Xᶜ X) ↔
    -- ... iff the sources can jointly deliver w to every other vertex
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      ∀ v, v ∉ Src → -netFlowOut G g v = w v := by
  constructor
  · exact ChenCapacityTerminals.Exact.Cert.demand_feasibility G Src w hw
  · rintro ⟨g, _, hbd, hbal⟩ X hX
    -- w(X) is the net inflow of X
    have hw_eq : X.sum w = X.sum fun v => -netFlowOut G g v := by
      apply sum_congr rfl
      intro v hv
      exact (hbal v (fun hvS => disjoint_left.mp hX hv hvS)).symm
    have hin : (X.sum fun v => (G.arcs.filter fun p => p.2 = v).sum fun p => g p.1 p.2) =
        (G.arcs.filter fun p => p.2 ∈ X).sum fun p => g p.1 p.2 :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    have hout : (X.sum fun v => (G.arcs.filter fun p => p.1 = v).sum fun p => g p.1 p.2) =
        (G.arcs.filter fun p => p.1 ∈ X).sum fun p => g p.1 p.2 :=
      sum_fiberwise_eq_sum_filter _ _ _ _
    have hnet : (X.sum fun v => -netFlowOut G g v) =
        ((G.arcs.filter fun p => p.2 ∈ X).sum fun p => g p.1 p.2) -
          (G.arcs.filter fun p => p.1 ∈ X).sum fun p => g p.1 p.2 := by
      unfold netFlowOut
      rw [← hin, ← hout, ← sum_sub_distrib]
      apply sum_congr rfl; intro v _; ring
    -- split both sums by the other endpoint; the internal arcs cancel
    have hs1 := sum_filter_add_sum_filter_not (G.arcs.filter fun p => p.2 ∈ X) (fun p => p.1 ∈ X)
      (fun p => g p.1 p.2)
    have hs2 := sum_filter_add_sum_filter_not (G.arcs.filter fun p => p.1 ∈ X) (fun p => p.2 ∈ X)
      (fun p => g p.1 p.2)
    rw [filter_filter, filter_filter] at hs1 hs2
    have hint : (G.arcs.filter fun p => p.2 ∈ X ∧ p.1 ∈ X) = G.arcs.filter fun p => p.1 ∈ X ∧ p.2 ∈ X := by
      apply filter_congr; intro p _; exact And.comm
    rw [hint] at hs1
    have hleave_nn : 0 ≤ (G.arcs.filter fun p => p.1 ∈ X ∧ ¬ p.2 ∈ X).sum fun p => g p.1 p.2 :=
      sum_nonneg fun p hp => (hbd p (mem_filter.mp hp).1).1
    have henter_le : ((G.arcs.filter fun p => p.2 ∈ X ∧ ¬ p.1 ∈ X).sum fun p => g p.1 p.2) ≤
        arcSum G G.cap Xᶜ X := by
      unfold arcSum arcsBetween
      have hfe : (G.arcs.filter fun p => p.2 ∈ X ∧ ¬ p.1 ∈ X) = G.arcs.filter fun p => p.1 ∈ Xᶜ ∧ p.2 ∈ X := by
        apply filter_congr; intro p _; rw [mem_compl]; exact And.comm
      rw [hfe]
      exact sum_le_sum fun p hp => (hbd p (mem_filter.mp hp).1).2
    rw [hw_eq, hnet]
    linarith
