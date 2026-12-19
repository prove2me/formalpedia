-- Prove2me | solution 1 for MixedPB.rebalancing_water_filling_is_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:47:38.60396+00:00
-- url     : https://prove2.me/submissions/e22271d9-6a2c-4f14-b1b4-c24c1eec8d21

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π b : Fin n → ℝ) (L : ℝ)
    (hb : ∀ i, b i = max 0 (L - π i))
    (hsum : ∑ i, b i = α * I.budget)
    (hlow : ∃ i, π i ≤ L) :
    IsRebalanced I α π b ∧ IsMinimumEndowment π b L := by
  have hmin : IsMinimumEndowment π b L := by
    refine ⟨fun i => ?_, ?_⟩
    · rw [hb i]; have := le_max_right 0 (L - π i); linarith
    · obtain ⟨j, hj⟩ := hlow
      exact ⟨j, by rw [hb j, max_eq_right (by linarith)]; ring⟩
  refine ⟨⟨⟨fun i => by rw [hb i]; exact le_max_left _ _, hsum⟩, L, hmin, ?_⟩, hmin⟩
  intro b' L' ⟨hb'0, hb'sum⟩ ⟨hL'le, _⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ := hlow
  have hge : ∀ i, b i ≤ b' i := fun i => by
    rw [hb i]; exact max_le (hb'0 i) (by have := hL'le i; linarith)
  have hstrict : b j < b' j := by
    rw [hb j, max_eq_right (by linarith)]; have := hL'le j; linarith
  have : ∑ i, b i < ∑ i, b' i :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, hstrict⟩
  linarith
