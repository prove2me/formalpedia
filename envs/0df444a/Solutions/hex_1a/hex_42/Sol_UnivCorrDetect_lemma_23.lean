-- Prove2me | solution 1 for UnivCorrDetect.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:32:30.458889+00:00
-- url     : https://prove2.me/submissions/43551584-2f7d-4241-9db3-5b310ac1ce43

import Mathlib

open Filter Topology

theorem solution (L : ℕ) (I : Fin L → ℝ) (J : Finset (Fin L) → ℝ) (R : Fin L → ℝ)
    (h115 : ∀ l, 0 < R l ∧ R l < I l)
    (h116 : ∀ S : Finset (Fin L), S.Nonempty → ∑ l ∈ S, R l < ∑ l ∈ S, I l - J S) :
    ∃ r : Fin L → ℝ, (∀ l, 0 < r l) ∧ (∀ l, R l + r l < I l) ∧
      (∀ S : Finset (Fin L), S.Nonempty → J S < ∑ l ∈ S, r l) := by
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), (0 < ε) ∧ (∀ l, ε < I l - R l) ∧
      ∀ S : Finset (Fin L), S.Nonempty → (S.card : ℝ) * ε < ∑ l ∈ S, I l - ∑ l ∈ S, R l - J S := by
    refine (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and (Filter.Eventually.and ?_ ?_)
    · refine Filter.eventually_all.2 fun l => ?_
      have : (0:ℝ) < I l - R l := by linarith [(h115 l).2]
      exact (eventually_lt_nhds this).filter_mono nhdsWithin_le_nhds
    · refine Filter.eventually_all.2 fun S => ?_
      by_cases hS : S.Nonempty
      · have h := h116 S hS
        have hc : Continuous fun ε : ℝ => (S.card : ℝ) * ε := continuous_const.mul continuous_id
        have := hc.continuousAt.eventually_lt (continuousAt_const (y := ∑ l ∈ S, I l - ∑ l ∈ S, R l - J S) (x := (0:ℝ)))
          (by show (S.card:ℝ) * 0 < _; rw [mul_zero]; linarith)
        exact (this.mono fun ε hε _ => hε).filter_mono nhdsWithin_le_nhds
      · exact Filter.Eventually.of_forall fun ε h => absurd h hS
  obtain ⟨ε, hε0, hε1, hε2⟩ := ev.exists
  refine ⟨fun l => I l - R l - ε, fun l => by linarith [hε1 l], fun l => by linarith, fun S hS => ?_⟩
  have := hε2 S hS
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
