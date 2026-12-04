-- Prove2me | solution 1 for LefebvreLemmas.comb_card_surjective_fin_bool
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:02.819859+00:00
-- url     : https://prove2.me/submissions/4fec7ef7-1458-4c7d-acd9-ab0fc955e0b6

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun f : Fin n → Bool => Function.Surjective f)).card = 2 ^ n - 2 := by
  -- a map to `Bool` that is not onto misses a value, hence is constant
  have hns : Finset.univ.filter (fun f : Fin n → Bool => ¬ Function.Surjective f)
      = {fun _ => true, fun _ => false} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      simp only [Function.Surjective, not_forall, not_exists] at h
      obtain ⟨b, hb⟩ := h
      cases b
      · left
        funext a
        simpa using hb a
      · right
        funext a
        simpa using hb a
    · rintro (rfl | rfl) hs
      · obtain ⟨a, ha⟩ := hs false
        simp at ha
      · obtain ⟨a, ha⟩ := hs true
        simp at ha
  have hne : (fun _ : Fin n => true) ≠ (fun _ => false) := by
    intro h
    simpa using congrFun h ⟨0, hn⟩
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun f => Function.Surjective f)
  rw [hns, Finset.card_pair hne, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at htot
  omega
