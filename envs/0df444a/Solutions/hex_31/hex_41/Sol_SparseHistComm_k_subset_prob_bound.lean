-- Prove2me | solution 1 for SparseHistComm.k_subset_prob_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:20:07.241154+00:00
-- url     : https://prove2.me/submissions/db931b08-57ed-428a-bf1e-3dc4f10355bc

import Mathlib

namespace SparseHistCommAux

theorem choose_ratio (k d : ℕ) (hkd : k ≤ d) :
    ∀ j : ℕ, j ≤ k →
      ((d - j).choose (k - j) : ℝ) / (d.choose k) = ∏ ℓ ∈ Finset.range j, ((k : ℝ) - ℓ) / (d - ℓ) := by
  have hC : (d.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkd).ne'
  intro j
  induction j with
  | zero => intro _; simp [hC]
  | succ j ih =>
    intro hj
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have key : (d - j) * (d - (j + 1)).choose (k - (j + 1))
        = (d - j).choose (k - j) * (k - j) := by
      have h1 : d - j = (d - (j + 1)) + 1 := by omega
      have h2 : k - j = (k - (j + 1)) + 1 := by omega
      rw [h1, h2]
      exact Nat.add_one_mul_choose_eq _ _
    have key' : ((d : ℝ) - j) * ((d - (j + 1)).choose (k - (j + 1)) : ℝ)
        = ((d - j).choose (k - j) : ℝ) * ((k : ℝ) - j) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) key
      push_cast [Nat.cast_sub (show j ≤ d by omega), Nat.cast_sub (show j ≤ k by omega)] at this
      linarith
    have hdj : ((d : ℝ) - j) ≠ 0 := by
      have : (j : ℝ) + 1 ≤ d := by exact_mod_cast (show j + 1 ≤ d by omega)
      linarith
    field_simp
    linarith [key']

theorem card_superset_le (d k : ℕ) (S : Finset (Fin d)) :
    (((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun x => S ⊆ x)).card
      ≤ (d - S.card).choose (k - S.card) := by
  have hT : ((Finset.univ : Finset (Fin d)) \ S).card = d - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hT, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun x => x \ S) ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hx
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hx.2, hx.1.2]
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hx hy
    have := congrArg (· ∪ S) hxy
    simpa [Finset.sdiff_union_of_subset hx.2, Finset.sdiff_union_of_subset hy.2] using this

theorem card_filter_le (d k j : ℕ) (I : Finset (Fin d)) :
    (((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun x => j ≤ (x ∩ I).card)).card
      ≤ I.card.choose j * (d - j).choose (k - j) := by
  classical
  calc _ ≤ ((I.powersetCard j).biUnion
        (fun S => ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun x => S ⊆ x))).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hx.2
        rw [Finset.mem_biUnion]
        refine ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans Finset.inter_subset_right, hSc⟩, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨hx.1, hS.trans Finset.inter_subset_left⟩
    _ ≤ ∑ S ∈ I.powersetCard j,
          (((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun x => S ⊆ x)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ S ∈ I.powersetCard j, (d - j).choose (k - j) := by
        apply Finset.sum_le_sum
        intro S hS
        have hc := (Finset.mem_powersetCard.1 hS).2
        have := card_superset_le d k S
        rwa [hc] at this
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

end SparseHistCommAux

open SparseHistCommAux in
theorem solution (k d : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hd : 2 ≤ d) :
    (∀ j : ℕ, j ≤ k →
      ((d - j).choose (k - j) : ℝ) / (d.choose k) = ∏ ℓ ∈ Finset.range j, ((k : ℝ) - ℓ) / (d - ℓ) ∧
      ∏ ℓ ∈ Finset.range j, ((k : ℝ) - ℓ) / (d - ℓ) ≤ ((k : ℝ) / d) ^ j ∧
      ((k : ℝ) / d) ^ j ≤ 1 / ((d / k : ℕ) : ℝ) ^ j) ∧
    (∀ (τ : ℝ), 0 < τ → τ < 1 → ∀ (I : Finset (Fin d)), (I.card : ℝ) ≤ k / τ →
      ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (((((Finset.univ : Finset (Fin d)).powersetCard k).filter
          (fun x => j ≤ (x ∩ I).card)).card : ℝ) / (d.choose k)
          ≤ (I.card.choose j : ℝ) * ((d - j).choose (k - j) : ℝ) / (d.choose k) ∧
        (I.card.choose j : ℝ) * ((d - j).choose (k - j) : ℝ) / (d.choose k)
          ≤ (I.card : ℝ) ^ j / j.factorial * (1 / ((d / k : ℕ) : ℝ) ^ j) ∧
        (I.card : ℝ) ^ j / j.factorial * (1 / ((d / k : ℕ) : ℝ) ^ j)
          ≤ (k / τ) ^ j / j.factorial * (1 / ((d / k : ℕ) : ℝ) ^ j) ∧
        (k / τ) ^ j / j.factorial * (1 / ((d / k : ℕ) : ℝ) ^ j)
          ≤ (k / (τ * ((d / k : ℕ) : ℝ))) ^ j)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm1 : 1 ≤ d / k := (Nat.one_le_div_iff (by omega)).2 hkd
  have hmpos : (0 : ℝ) < ((d / k : ℕ) : ℝ) := by exact_mod_cast (show 0 < d / k by omega)
  have hmk : ((d / k : ℕ) : ℝ) * k ≤ d := by exact_mod_cast Nat.div_mul_le_self d k
  have hCpos : (0 : ℝ) < d.choose k := by exact_mod_cast Nat.choose_pos hkd
  -- k/d ≤ 1/m
  have hkd_m : (k : ℝ) / d ≤ 1 / ((d / k : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hdpos hmpos]; linarith
  have hpow : ∀ j : ℕ, ((k : ℝ) / d) ^ j ≤ 1 / ((d / k : ℕ) : ℝ) ^ j := by
    intro j
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hkd_m j
  have hprod : ∀ j : ℕ, j ≤ k →
      ∏ ℓ ∈ Finset.range j, ((k : ℝ) - ℓ) / (d - ℓ) ≤ ((k : ℝ) / d) ^ j := by
    intro j hj
    rw [show ((k : ℝ) / d) ^ j = ∏ _ℓ ∈ Finset.range j, ((k : ℝ) / d) by
      rw [Finset.prod_const, Finset.card_range]]
    apply Finset.prod_le_prod
    · intro ℓ hℓ
      have hl := Finset.mem_range.1 hℓ
      have h1 : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast (show ℓ + 1 ≤ k by omega)
      have h2 : (k : ℝ) ≤ d := by exact_mod_cast hkd
      apply div_nonneg <;> linarith
    · intro ℓ hℓ
      have hl := Finset.mem_range.1 hℓ
      have h1 : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast (show ℓ + 1 ≤ k by omega)
      have h2 : (k : ℝ) ≤ d := by exact_mod_cast hkd
      have hl0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      rw [div_le_div_iff₀ (by linarith) hdpos]
      nlinarith
  have hratio_le : ∀ j : ℕ, j ≤ k →
      ((d - j).choose (k - j) : ℝ) / (d.choose k) ≤ 1 / ((d / k : ℕ) : ℝ) ^ j := by
    intro j hj
    rw [choose_ratio k d hkd j hj]
    exact (hprod j hj).trans (hpow j)
  refine ⟨fun j hj => ⟨choose_ratio k d hkd j hj, hprod j hj, hpow j⟩, ?_⟩
  intro τ hτ hτ1 I hI j hj1 hjk
  have hfact : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right hCpos]
    exact_mod_cast card_filter_le d k j I
  · rw [mul_div_assoc]
    apply mul_le_mul (Nat.choose_le_pow_div j I.card) (hratio_le j hjk) (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hI j
  · have e : ((k : ℝ) / (τ * ((d / k : ℕ) : ℝ))) ^ j = (k / τ) ^ j * (1 / ((d / k : ℕ) : ℝ) ^ j) := by
      rw [div_mul_eq_div_div, div_pow, div_pow, mul_one_div]
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_self (by positivity) hfact
