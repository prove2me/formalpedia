-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.global_min_via_pair_flows
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:11:31.656778+00:00
-- url     : https://prove2.me/submissions/1a5921b9-cec4-4b2e-aa33-7c67e90f10db

import Theorems.hex_45.hex_52.Thm_ChenCapacityTerminals_Exact_Oracle_rooted_min_via_pair_flows
import Theorems.hex_3e.hex_ad.Thm_ChenCapacityTerminals_Exact_global_candidate_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices \ {r}).Nonempty) :
    -- rooted optima of G and of its reversal, each the shore of a single pair flow from r
    ∃ (t s : ℕ) (X Y : Finset ℕ),
      OptimalPair G r t X ∧ OptimalRoot G r X ∧
      OptimalPair (reverseNetwork G) r s Y ∧ OptimalRoot (reverseNetwork G) r Y ∧
      -- the cheaper of X and the complement of Y is a global minimum cut of G
      OptimalGlobal G (if cut G X ≤ cut G (G.vertices \ Y) then X else G.vertices \ Y) := by
  have hVr : (reverseNetwork G).Valid := by
    intro e he
    simp only [reverseNetwork, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨(hV a ha).2.1, (hV a ha).1, (hV a ha).2.2⟩
  have hloopr : ∀ e ∈ (reverseNetwork G).arcs, e.tail ≠ e.head := by
    intro e he
    simp only [reverseNetwork, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact (hloop a ha).symm
  obtain ⟨-, t, -, -, X, -, -, -, hXp, hXr, -⟩ := Oracle.rooted_min_via_pair_flows G hV hloop r hr hn
  obtain ⟨-, s, -, -, Y, -, -, -, hYp, hYr, -⟩ :=
    Oracle.rooted_min_via_pair_flows (reverseNetwork G) hVr hloopr r hr hn
  exact ⟨t, s, X, Y, hXp, hXr, hYp, hYr, global_candidate_optimal G r hr hV X Y hXr hYr⟩
