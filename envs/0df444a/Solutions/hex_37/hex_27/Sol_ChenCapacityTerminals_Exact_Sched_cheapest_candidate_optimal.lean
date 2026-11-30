-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.cheapest_candidate_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:01:07.855443+00:00
-- url     : https://prove2.me/submissions/e1eb9a66-1a23-40b6-8ddc-b6e795d17f16

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (r : ℕ) (cands : List (Finset ℕ))
    -- every reported candidate is an original rooted sink side ...
    (hside : ∀ C ∈ cands, RootSide G r C)
    -- ... and the candidates of the good scale include a rooted optimum
    (hopt : ∃ S ∈ cands, OptimalRoot G r S) :
    -- the cheapest candidate exists and every cheapest candidate is a rooted optimum
    (∃ C ∈ cands, ∀ D ∈ cands, cut G C ≤ cut G D) ∧
    ∀ C ∈ cands, (∀ D ∈ cands, cut G C ≤ cut G D) → OptimalRoot G r C := by
  classical
  obtain ⟨S, hS, hSopt⟩ := hopt
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hmin⟩ := cands.toFinset.exists_min_image (cut G) ⟨S, List.mem_toFinset.mpr hS⟩
    exact ⟨C, List.mem_toFinset.mp hC, fun D hD => hmin D (List.mem_toFinset.mpr hD)⟩
  · intro C hC hmin
    refine ⟨hside C hC, fun Y hY => ?_⟩
    exact le_trans (hmin S hS) (hSopt.2 Y hY)
