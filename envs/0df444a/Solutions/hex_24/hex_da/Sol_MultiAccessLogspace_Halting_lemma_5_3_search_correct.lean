-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_3_search_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:40:54.074799+00:00
-- url     : https://prove2.me/submissions/e6aea319-1a98-48eb-accb-2e62ec5f4b85

import Mathlib

theorem solution {V : Type} (f : V → Option V) (S : Set V) (uacc ustart uend : V)
    (hacc : f uacc = none) (hend : f uend = none) (k : ℕ)
    (hk : (fun o => Option.bind o f)^[k] (some ustart) = some uend)
    (hS : ∀ i ≤ k, ∃ w ∈ S, (fun o => Option.bind o f)^[i] (some ustart) = some w) :
    (∃ n, (fun o => Option.bind o f)^[n] (some ustart) = some uacc ∧
        ∀ i ≤ n, ∃ w ∈ S, (fun o => Option.bind o f)^[i] (some ustart) = some w) ↔
      uend = uacc := by
  set g : Option V → Option V := fun o => Option.bind o f with hg
  have gnone : ∀ m, g^[m] none = none := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply']; simp [ih, g]
  have halt : ∀ u, f u = none → ∀ m, 0 < m → g^[m] (some u) = none := by
    intro u hu m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply]; simp [g, hu, gnone]
  constructor
  · rintro ⟨n, hn, -⟩
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + n := ⟨k - n, by omega⟩
      rw [Function.iterate_add_apply, hn, halt _ hacc j (by omega)] at hk; cases hk
    · rw [hn] at hk; exact (Option.some.inj hk).symm
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
      rw [Function.iterate_add_apply, hk, halt _ hend j (by omega)] at hn; cases hn
  · rintro rfl; exact ⟨k, hk, hS⟩
