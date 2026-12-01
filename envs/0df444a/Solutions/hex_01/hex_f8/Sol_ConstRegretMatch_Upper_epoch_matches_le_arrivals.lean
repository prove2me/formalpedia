-- Prove2me | solution 1 for ConstRegretMatch.Upper.epoch_matches_le_arrivals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:51:10.617624+00:00
-- url     : https://prove2.me/submissions/e160d1d7-6907-4be1-adcb-a25b95a75c00

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving

open ConstRegretMatch.Upper

namespace EpochMatches

variable {n d : ℕ}

/-- No active match can be formed from a post-match queue: some participating type is empty. -/
lemma post_has_empty (N : MatchingNetwork n d) (r : Fin d → ℝ) (hr : IsMatchValues r)
    (z : Fin d → ℝ) (Qp : Finset (Fin n)) (sel : (Fin n → ℕ) → Fin d → ℕ)
    (hsel : IsResolvingSelection N r (Mzero z) sel) (q : Fin n → ℕ) (m : Fin d)
    (hm : m ∉ Mzero z) : ∃ i ∈ N.A m, postMatch N sel Qp q i = 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hf, h0, hopt⟩ := hsel q
  let y : Fin d → ℕ := sel q + Pi.single m 1
  have hfy : StaticFeasible N q y := by
    intro i
    by_cases hi : i ∈ N.A m
    · have hpi := hcon i hi
      have hiQ : i ∉ Qp := by
        intro h; apply hpi; simp [postMatch, h]
      simp only [postMatch, hiQ, if_false] at hpi
      have hfi := hf i
      have : ∑ m', N.inc i m' * y m' = ∑ m', N.inc i m' * sel q m' + 1 := by
        simp only [y, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single m]
        · simp [MatchingNetwork.inc, hi]
        · intro b _ hb; simp [Pi.single_apply, hb]
        · simp
      rw [this]; omega
    · have : ∑ m', N.inc i m' * y m' = ∑ m', N.inc i m' * sel q m' := by
        simp only [y, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]
        have : ∑ m', N.inc i m' * Pi.single (M := fun _ => ℕ) m 1 m' = 0 := by
          rw [Finset.sum_eq_single m]
          · simp [MatchingNetwork.inc, hi]
          · intro b _ hb; simp [Pi.single_apply, hb]
          · simp
        rw [this, add_zero]
      rw [this]; exact hf i
  have hy0 : ∀ m' ∈ Mzero z, y m' = 0 := by
    intro m' hm'
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    simp [y, h0 m' hm', Pi.single_apply, hne]
  have := hopt y hfy hy0
  have hval : ∑ m', r m' * (y m' : ℝ) = ∑ m', r m' * (sel q m' : ℝ) + r m := by
    simp only [y, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  rw [hval] at this
  linarith [hr m]

end EpochMatches

open EpochMatches

theorem solution {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (hr : IsMatchValues r) (z : Fin d → ℝ) (s : Fin n → ℝ)
    (sel : (Fin n → ℕ) → Fin d → ℕ) (hsel : IsResolvingSelection N r (Mzero z) sel)
    (τ k : ℕ) (ω : ℕ → Fin n) :
    ∑ m, sel (epochQueue N sel (Qplus s) τ (k + 1) ω) m ≤
      ∑ i, arrivalsBetween ω (k * τ) ((k + 1) * τ) i := by
  classical
  set p := postMatch N sel (Qplus s) (epochQueue N sel (Qplus s) τ k ω) with hp
  set a := fun i => arrivalsBetween ω (k * τ) ((k + 1) * τ) i with ha
  have hq : epochQueue N sel (Qplus s) τ (k + 1) ω = fun i => p i + a i := rfl
  rw [hq]
  set q : Fin n → ℕ := fun i => p i + a i
  set y := sel q
  obtain ⟨hf, h0, -⟩ := hsel q
  -- choose, for each match, a participating type that is empty after the previous epoch
  have hex : ∀ m, ∃ i ∈ N.A m, p i = 0 ∨ y m = 0 := by
    intro m
    by_cases hm : m ∈ Mzero z
    · obtain ⟨i, hi⟩ : (N.A m).Nonempty := by
        rw [← Finset.card_pos]; have := N.two_le_card m; omega
      exact ⟨i, hi, Or.inr (h0 m hm)⟩
    · obtain ⟨i, hi, hpi⟩ := post_has_empty N r hr z (Qplus s) sel hsel
        (epochQueue N sel (Qplus s) τ k ω) m hm
      exact ⟨i, hi, Or.inl hpi⟩
  choose f hfA hf0 using hex
  rw [← Finset.sum_fiberwise Finset.univ f (fun m => y m)]
  apply Finset.sum_le_sum
  intro i _
  by_cases hpi : p i = 0
  · calc ∑ m ∈ Finset.univ.filter (fun m => f m = i), y m
        ≤ ∑ m ∈ Finset.univ.filter (fun m => f m = i), N.inc i m * y m := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_filter] at hm
          have : i ∈ N.A m := hm.2 ▸ hfA m
          simp [MatchingNetwork.inc, this]
      _ ≤ ∑ m, N.inc i m * y m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
      _ ≤ q i := hf i
      _ = a i := by simp [q, hpi]
  · have : ∑ m ∈ Finset.univ.filter (fun m => f m = i), y m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_filter] at hm
      rcases hf0 m with h | h
      · exact absurd (hm.2 ▸ h) hpi
      · exact h
    rw [this]; exact Nat.zero_le _
