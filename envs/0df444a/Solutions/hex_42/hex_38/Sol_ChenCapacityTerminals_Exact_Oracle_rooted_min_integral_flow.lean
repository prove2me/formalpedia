-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.rooted_min_integral_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:35:40.739137+00:00
-- url     : https://prove2.me/submissions/9510788e-0eff-4c7b-bd4a-84af12e6d585

import Theorems.hex_b0.hex_56.Thm_ChenCapacityTerminals_Exact_Oracle_pair_max_flow_integral
import Theorems.hex_45.hex_52.Thm_ChenCapacityTerminals_Exact_Oracle_rooted_min_via_pair_flows

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, e.capacity = n)
    (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices \ {r}).Nonempty) :
    -- with integer capacities, some nonroot t admits an integral r-to-t flow whose value is the
    -- rooted minimum, certified by a rooted optimal sink side X containing t
    ∃ t ∈ G.vertices \ {r}, ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, ∃ n : ℤ, g u v = n) ∧
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight G {u} {v}) ∧
      (∀ v ∈ G.vertices, v ≠ r → v ≠ t →
        (G.vertices.sum fun u => g u v) - (G.vertices.sum fun w => g v w) = 0) ∧
      (G.vertices.sum fun u => g u t) - (G.vertices.sum fun w => g t w) = cut G X ∧
      OptimalPair G r t X ∧ OptimalRoot G r X ∧ (∃ n : ℤ, cut G X = n) := by
  obtain ⟨-, t, ht, -, X, -, -, -, hXpair, hXroot, -⟩ :=
    Oracle.rooted_min_via_pair_flows G hV hloop r hr hn
  have htV : t ∈ G.vertices := (mem_sdiff.mp ht).1
  have hrt : r ≠ t := fun h => (mem_sdiff.mp ht).2 (mem_singleton.mpr h.symm)
  obtain ⟨val, g, X', hgZ, hgb, hgc, hgv, hX', hcX', hmin⟩ :=
    Oracle.pair_max_flow_integral G hV hloop hZ r t hr htV hrt
  have hval : val = cut G X := le_antisymm (hmin X hXpair.1) (hcX' ▸ hXpair.2 X' hX')
  refine ⟨t, ht, g, X, hgZ, hgb, hgc, hgv.trans hval, hXpair, hXroot, ?_⟩
  -- the net inflow at t of an integral flow is an integer
  have hsum : ∀ (s : Finset ℕ) (h : ℕ → ℝ), (∀ u, ∃ n : ℤ, h u = n) →
      ∃ n : ℤ, s.sum h = n := by
    intro s h hh
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨k, hk⟩ := hh a
      obtain ⟨m, hm⟩ := ih
      exact ⟨k + m, by rw [sum_insert ha, hk, hm]; push_cast; ring⟩
  obtain ⟨a, ha⟩ := hsum G.vertices (fun u => g u t) (fun u => hgZ u t)
  obtain ⟨c, hc⟩ := hsum G.vertices (fun w => g t w) (fun w => hgZ t w)
  exact ⟨a - c, by rw [← hval, ← hgv, ha, hc]; push_cast; ring⟩
