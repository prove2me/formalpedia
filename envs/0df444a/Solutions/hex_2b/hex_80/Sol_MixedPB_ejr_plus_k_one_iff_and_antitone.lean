-- Prove2me | solution 1 for MixedPB.ejr_plus_k_one_iff_and_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:52:51.017956+00:00
-- url     : https://prove2.me/submissions/9af6520f-69f6-4540-b7a6-069783d6360f

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (k k' : ℕ) (Pstar : Finset P) :
    (EJRPlusK I α 1 Pstar ↔ EJRPlus I α Pstar) ∧
    (k ≤ k' → α' ≤ α → EJRPlusK I α k Pstar → EJRPlusK I α' k' Pstar) := by
  constructor
  · constructor
    · intro h N' hN' p hp
      obtain ⟨i, hi, hlt⟩ := h N' hN' {p} (Finset.singleton_subset_iff.2 hp) rfl
      exact ⟨i, hi, by simpa [costSet] using hlt⟩
    · intro h N' hN' Q hQ hcard
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 hcard
      obtain ⟨i, hi, hlt⟩ := h N' hN' p (Finset.singleton_subset_iff.1 hQ)
      exact ⟨i, hi, by simpa [costSet] using hlt⟩
  · intro hkk hαα h N' hN' Q hQ hcard
    obtain ⟨Q₀, hQ₀Q, hQ₀card⟩ := Finset.exists_subset_card_eq (s := Q) (n := k) (by omega)
    obtain ⟨i, hi, hlt⟩ := h N' hN' Q₀ (hQ₀Q.trans hQ) hQ₀card
    refine ⟨i, hi, ?_⟩
    have hc : costSet I Q₀ ≤ costSet I Q :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ₀Q fun q _ _ => (I.cost_pos q).le
    have hnn : 0 ≤ (N'.card : ℝ) * I.budget / (n : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) I.budget_pos.le) (Nat.cast_nonneg _)
    have : α' * (N'.card : ℝ) * I.budget / (n : ℝ) ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hαα hnn
      calc α' * (N'.card : ℝ) * I.budget / (n : ℝ) = α' * ((N'.card : ℝ) * I.budget / (n : ℝ)) := by
            ring
        _ ≤ α * ((N'.card : ℝ) * I.budget / (n : ℝ)) := this
        _ = α * (N'.card : ℝ) * I.budget / (n : ℝ) := by ring
    linarith
