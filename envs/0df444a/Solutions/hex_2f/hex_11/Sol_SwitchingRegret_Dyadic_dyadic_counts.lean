-- Prove2me | solution 1 for SwitchingRegret.Dyadic.dyadic_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:49.050542+00:00
-- url     : https://prove2.me/submissions/84e10f57-68ab-4996-b9ef-0805a79f35d7

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.AlgC

lemma mem_rounds_iff {T : ℕ} (J : Dyad T) (t : ℕ) :
    t ∈ rounds J ↔ 1 ≤ t ∧ (t - 1) / 2 ^ J.2.val = J.1.val := by
  unfold rounds first last
  rw [Finset.mem_Icc]
  have hp : 0 < 2 ^ J.2.val := by positivity
  rw [Nat.div_eq_iff hp]
  set k := J.1.val
  set m := 2 ^ J.2.val
  have : (k + 1) * m = k * m + m := by ring
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, by omega⟩

lemma first_le_last {T : ℕ} (J : Dyad T) : first J ≤ last J := by
  unfold first last
  have hp : 1 ≤ 2 ^ J.2.val := Nat.one_le_two_pow
  have : (J.1.val + 1) * 2 ^ J.2.val = J.1.val * 2 ^ J.2.val + 2 ^ J.2.val := by ring
  omega

lemma card_rounds {T : ℕ} (J : Dyad T) : (rounds J).card = 2 ^ J.2.val := by
  unfold rounds first last
  rw [Nat.card_Icc, add_one_mul]
  generalize 2 ^ J.2.val = m
  omega

lemma h_le_log {T : ℕ} {J : Dyad T} (hJ : J ∈ dyadics T) : J.2.val ≤ Nat.log 2 T := by
  unfold dyadics at hJ
  rw [Finset.mem_filter] at hJ
  have h1 : 2 ^ J.2.val ≤ last J := by
    unfold last; exact Nat.le_mul_of_pos_left _ (by omega)
  exact Nat.le_log_of_pow_le (by norm_num) (h1.trans hJ.2)

lemma last_le {T : ℕ} {J : Dyad T} (hJ : J ∈ dyadics T) : last J ≤ T := by
  unfold dyadics at hJ; exact (Finset.mem_filter.mp hJ).2

lemma odd_mul_pow_inj {k h k' h' : ℕ} (e : (2 * k + 1) * 2 ^ h = (2 * k' + 1) * 2 ^ h') :
    k = k' ∧ h = h' := by
  have key : ∀ {a b c d : ℕ}, b < d → (2 * a + 1) * 2 ^ b ≠ (2 * c + 1) * 2 ^ d := by
    intro a b c d hbd he
    obtain ⟨r, rfl⟩ : ∃ r, d = b + 1 + r := ⟨d - b - 1, by omega⟩
    have : (2 * a + 1) * 2 ^ b = ((2 * c + 1) * 2 * 2 ^ r) * 2 ^ b := by
      rw [he]; ring
    have h2 := Nat.eq_of_mul_eq_mul_right (by positivity) this
    have h3 : 2 * a + 1 = 2 * ((2 * c + 1) * 2 ^ r) := by rw [h2]; ring
    omega
  rcases lt_trichotomy h h' with hl | rfl | hl
  · exact absurd e (key hl)
  · have := Nat.eq_of_mul_eq_mul_right (by positivity) e
    exact ⟨by omega, rfl⟩
  · exact absurd e.symm (key hl)

end SwitchingRegret.Dyadic.AlgC

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.AlgC

theorem solution (T : ℕ) (hT : 1 ≤ T) :
    (dyadics T).card ≤ 2 * T ∧
      (∀ J ∈ dyadics T, 1 ≤ first J ∧ first J ≤ last J ∧ last J ≤ T ∧
        (rounds J).card = 2 ^ J.2.val) ∧
      (∑ J ∈ dyadics T, ((rounds J).card : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 T : ℝ) + 1) ∧
      (∀ t, ((dyadics T).filter fun J => t ∈ rounds J).card ≤ Nat.log 2 T + 1) ∧
      (∀ J ∈ dyadics T, ∀ J' ∈ dyadics T,
        rounds J ⊆ rounds J' ∨ rounds J' ⊆ rounds J ∨ Disjoint (rounds J) (rounds J')) ∧
      (∀ J ∈ dyadics T, ∀ J' ∈ dyadics T, rounds J = rounds J' → J = J') := by
  -- per-round count
  have hcount : ∀ t, ((dyadics T).filter fun J => t ∈ rounds J).card ≤ Nat.log 2 T + 1 := by
    intro t
    have := Finset.card_le_card_of_injOn (fun J : Dyad T => J.2.val)
      (s := (dyadics T).filter fun J => t ∈ rounds J) (t := Finset.range (Nat.log 2 T + 1)) ?_ ?_
    · simpa using this
    · intro J hJ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hJ
      simp only [Finset.coe_range, Set.mem_Iio]
      have := h_le_log hJ.1
      omega
    · intro J hJ J' hJ' he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hJ hJ'
      have a := (mem_rounds_iff J t).mp hJ.2
      have b := (mem_rounds_iff J' t).mp hJ'.2
      simp only at he
      have h2 : J.2 = J'.2 := Fin.ext he
      have h1 : J.1 = J'.1 := by
        apply Fin.ext; rw [← a.2, ← b.2, he]
      exact Prod.ext h1 h2
  refine ⟨?_, ?_, ?_, hcount, ?_, ?_⟩
  · -- card ≤ 2T via (2k+1)2^h injection
    have := Finset.card_le_card_of_injOn (fun J : Dyad T => (2 * J.1.val + 1) * 2 ^ J.2.val)
      (s := dyadics T) (t := Finset.range (2 * T)) ?_ ?_
    · simpa using this
    · intro J hJ
      have hl := last_le (Finset.mem_coe.mp hJ)
      simp only [Finset.coe_range, Set.mem_Iio]
      unfold last at hl
      have hp : 1 ≤ 2 ^ J.2.val := Nat.one_le_two_pow
      have : (2 * J.1.val + 1) * 2 ^ J.2.val + 2 ^ J.2.val = 2 * ((J.1.val + 1) * 2 ^ J.2.val) := by ring
      omega
    · intro J _ J' _ he
      obtain ⟨h1, h2⟩ := odd_mul_pow_inj he
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro J hJ
    refine ⟨by unfold first; omega, first_le_last J, last_le hJ, card_rounds J⟩
  · -- double counting
    have hsub : ∀ J ∈ dyadics T, rounds J = (Finset.Icc 1 T).filter (fun t => t ∈ rounds J) := by
      intro J hJ
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ht
        have := Finset.mem_Icc.mp ht
        have hl := last_le hJ
        refine ⟨⟨?_, ?_⟩, ht⟩
        · unfold first at this; omega
        · exact this.2.trans hl
      · exact fun h => h.2
    have e1 : (∑ J ∈ dyadics T, ((rounds J).card : ℝ)) =
        ∑ t ∈ Finset.Icc 1 T, (((dyadics T).filter fun J => t ∈ rounds J).card : ℝ) := by
      have : (∑ J ∈ dyadics T, (rounds J).card) =
          ∑ t ∈ Finset.Icc 1 T, ((dyadics T).filter fun J => t ∈ rounds J).card := by
        rw [Finset.sum_congr rfl (fun J hJ => congrArg Finset.card (hsub J hJ))]
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast this
    rw [e1]
    calc (∑ t ∈ Finset.Icc 1 T, (((dyadics T).filter fun J => t ∈ rounds J).card : ℝ))
        ≤ ∑ t ∈ Finset.Icc 1 T, ((Nat.log 2 T : ℝ) + 1) := by
          apply Finset.sum_le_sum; intro t _; exact_mod_cast hcount t
      _ = (T : ℝ) * ((Nat.log 2 T : ℝ) + 1) := by simp; ring
  · intro J _ J' _
    -- WLOG on levels
    have main : ∀ A B : Dyad T, A.2.val ≤ B.2.val →
        rounds A ⊆ rounds B ∨ Disjoint (rounds A) (rounds B) := by
      intro A B hAB
      by_cases hd : Disjoint (rounds A) (rounds B)
      · exact Or.inr hd
      · left
        rw [Finset.not_disjoint_iff] at hd
        obtain ⟨t, htA, htB⟩ := hd
        have a := (mem_rounds_iff A t).mp htA
        have b := (mem_rounds_iff B t).mp htB
        have hpow : 2 ^ B.2.val = 2 ^ A.2.val * 2 ^ (B.2.val - A.2.val) := by
          rw [← pow_add]; congr 1; omega
        have key : A.1.val / 2 ^ (B.2.val - A.2.val) = B.1.val := by
          rw [← a.2, Nat.div_div_eq_div_mul, ← hpow, b.2]
        intro s hs
        have c := (mem_rounds_iff A s).mp hs
        rw [mem_rounds_iff]
        refine ⟨c.1, ?_⟩
        rw [hpow, ← Nat.div_div_eq_div_mul, c.2, key]
    rcases le_total J.2.val J'.2.val with h | h
    · rcases main J J' h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    · rcases main J' J h with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1.symm)
  · intro J _ J' _ he
    have hc : 2 ^ J.2.val = 2 ^ J'.2.val := by rw [← card_rounds, ← card_rounds, he]
    have h2 : J.2.val = J'.2.val := Nat.pow_right_injective (le_refl 2) hc
    have hmem : first J ∈ rounds J' := he ▸ Finset.mem_Icc.mpr ⟨le_rfl, first_le_last J⟩
    have c := ((mem_rounds_iff J' _).mp hmem).2
    have hfm : first J - 1 = J.1.val * 2 ^ J.2.val := by unfold first; omega
    rw [hfm, ← h2, Nat.mul_div_cancel _ (by positivity)] at c
    exact Prod.ext (Fin.ext c) (Fin.ext h2)
