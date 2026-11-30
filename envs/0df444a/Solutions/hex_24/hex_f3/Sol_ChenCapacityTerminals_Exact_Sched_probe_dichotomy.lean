-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.probe_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:43:52.239555+00:00
-- url     : https://prove2.me/submissions/dd611408-2e7c-4b39-b7bc-83c45f71879f

import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (P : Finset ℕ) (hP : P ⊆ G.vertices.erase r) (hPne : P.Nonempty) :
    -- a cheapest shore among the probes r-to-p, p ∈ P, exists ...
    (∃ p ∈ P, ∀ q ∈ P, cut G (O ⟨G, r, p⟩).shore ≤ cut G (O ⟨G, r, q⟩).shore) ∧
    -- ... and every cheapest probe shore either is already a rooted optimum,
    -- or else every rooted optimum avoids all probed vertices
    ∀ p ∈ P, (∀ q ∈ P, cut G (O ⟨G, r, p⟩).shore ≤ cut G (O ⟨G, r, q⟩).shore) →
      OptimalPair G r p (O ⟨G, r, p⟩).shore ∧
      (OptimalRoot G r (O ⟨G, r, p⟩).shore ∨ ∀ S, OptimalRoot G r S → Disjoint S P) := by
  have hfw : ∀ t ∈ G.vertices.erase r, OptimalPair G r t (O ⟨G, r, t⟩).shore := by
    intro t ht
    have hQ : (⟨G, r, t⟩ : ExactQuery).Valid :=
      ⟨hV, hr, mem_of_mem_erase ht, fun h => ne_of_mem_erase ht h.symm⟩
    exact flowCutAnswer_optimal G r t _ _ (hO _ hQ).2
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun t => cut G (O ⟨G, r, t⟩).shore) hPne
    exact ⟨p, hp, hmin⟩
  · intro p hp hmin
    refine ⟨hfw p (hP hp), ?_⟩
    by_cases hS : ∃ S, OptimalRoot G r S ∧ ¬ Disjoint S P
    · left
      obtain ⟨S, hSopt, hSP⟩ := hS
      obtain ⟨u, huS, huP⟩ := Finset.not_disjoint_iff.1 hSP
      have hu : u ∈ G.vertices.erase r := hP huP
      refine ⟨(hfw p (hP hp)).1.1, fun Y hY => ?_⟩
      have h1 := hmin u huP
      have h2 := (hfw u hu).2 S ⟨hSopt.1, huS⟩
      have h3 := hSopt.2 Y hY
      linarith
    · right
      intro S hSopt
      by_contra h
      exact hS ⟨S, hSopt, h⟩
