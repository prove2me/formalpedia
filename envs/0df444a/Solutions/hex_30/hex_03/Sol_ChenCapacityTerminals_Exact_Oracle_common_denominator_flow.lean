-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.common_denominator_flow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:39:51.842849+00:00
-- url     : https://prove2.me/submissions/8f1d5109-56a7-4488-a452-5439b31e116a

import Theorems.hex_93.hex_5f.Thm_ChenCapacityTerminals_Exact_Oracle_capacity_scaling
import Theorems.hex_0d.hex_1c.Thm_ChenCapacityTerminals_Exact_Oracle_integral_flow_cut_answer

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (D : ℕ) (hD : 0 < D)
    -- every capacity has denominator dividing D
    (hZ : ∀ e ∈ G.arcs, ∃ n : ℤ, (D : ℝ) * e.capacity = n)
    (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) (hst : s ≠ t) :
    -- there is a maximum flow with values in (1/D)ℤ, together with a minimum s-t cut
    ∃ (flow : ℕ → ℝ) (X : Finset ℕ), FlowCutAnswer G s t flow X ∧ OptimalPair G s t X ∧
      ∀ i, ∃ n : ℤ, (D : ℝ) * flow i = n := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  let Gc : Network := ⟨G.vertices, G.arcs.map fun e => ⟨e.tail, e.head, (D : ℝ) * e.capacity⟩⟩
  have S1 := ChenCapacityTerminals.Exact.Oracle.capacity_scaling G (D : ℝ) hDr s t
  have hGcV : Gc.Valid := S1.2.1.2 hV
  have hGcloop : ∀ e ∈ Gc.arcs, e.tail ≠ e.head := by
    intro e he
    simp only [Gc, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hloop e' he'
  have hGcZ : ∀ e ∈ Gc.arcs, ∃ n : ℤ, e.capacity = n := by
    intro e he
    simp only [Gc, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact hZ e' he'
  obtain ⟨f, X, hfca, hopt, hint⟩ :=
    ChenCapacityTerminals.Exact.Oracle.integral_flow_cut_answer Gc hGcV hGcloop hGcZ s t hs ht hst
  -- scale back by 1/D
  have S2 := ChenCapacityTerminals.Exact.Oracle.capacity_scaling Gc (1 / (D : ℝ)) (by positivity) s t
  have hback : (⟨Gc.vertices, Gc.arcs.map fun e => ⟨e.tail, e.head, 1 / (D : ℝ) * e.capacity⟩⟩ : Network) = G := by
    obtain ⟨V, A⟩ := G
    simp only [Gc, List.map_map]
    congr 1
    conv_rhs => rw [← List.map_id A]
    apply List.map_congr_left
    intro e _
    obtain ⟨a, b, c⟩ := e
    simp only [Function.comp_apply, id]
    congr 1
    field_simp
  have hfca' := S2.2.2.2 f X hfca
  rw [hback] at hfca'
  refine ⟨fun i => 1 / (D : ℝ) * f i, X, hfca', (S1.2.2.1 X).1 hopt, fun i => ?_⟩
  obtain ⟨n, hn⟩ := hint i
  refine ⟨n, ?_⟩
  simp only
  rw [← hn]
  field_simp
