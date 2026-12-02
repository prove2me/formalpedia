-- Prove2me | solution 1 for NearOptOWF.max_load_random_function
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:10:53.545204+00:00
-- url     : https://prove2.me/submissions/399d703f-65d4-45fe-89a7-77179324128c

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

section
namespace NearOptOWF.Dev.MaxLoad

open Finset

theorem card_bad_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (t : ℕ) :
    (univ.filter fun R : α → β => ∃ y, t ≤ (univ.filter fun x => R x = y).card).card ≤
      Fintype.card β * (Fintype.card α).choose t * (Fintype.card β) ^ (Fintype.card α - t) := by
  classical
  have hsub : (univ.filter fun R : α → β => ∃ y, t ≤ (univ.filter fun x => R x = y).card) ⊆
      (univ : Finset β).biUnion fun y => (powersetCard t (univ : Finset α)).biUnion fun S =>
        Fintype.piFinset (fun x => if x ∈ S then ({y} : Finset β) else univ) := by
    intro R hR
    simp only [mem_filter, mem_univ, true_and] at hR
    obtain ⟨y, hy⟩ := hR
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hy
    simp only [mem_biUnion, mem_univ, true_and, mem_powersetCard, Fintype.mem_piFinset]
    refine ⟨y, S, ⟨subset_univ _, hSc⟩, fun x => ?_⟩
    by_cases hx : x ∈ S
    · have := hS hx
      simp only [mem_filter, mem_univ, true_and] at this
      simp [hx, this]
    · simp [hx]
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le).trans ?_
  have : ∀ y : β, ((powersetCard t (univ : Finset α)).biUnion fun S =>
        Fintype.piFinset (fun x => if x ∈ S then ({y} : Finset β) else univ)).card ≤
      (Fintype.card α).choose t * (Fintype.card β) ^ (Fintype.card α - t) := by
    intro y
    refine (card_biUnion_le).trans ?_
    have h2 : ∀ S ∈ powersetCard t (univ : Finset α),
        (Fintype.piFinset (fun x => if x ∈ S then ({y} : Finset β) else univ)).card =
          (Fintype.card β) ^ (Fintype.card α - t) := by
      intro S hS
      rw [mem_powersetCard] at hS
      rw [Fintype.card_piFinset]
      have : ∀ x, (if x ∈ S then ({y} : Finset β) else univ).card =
          if x ∈ S then 1 else Fintype.card β := by
        intro x; split_ifs <;> simp
      simp only [this]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
      · simp [Finset.filter_mem_eq_inter, hS.2]
      
    rw [Finset.sum_congr rfl h2]
    simp [Finset.card_powersetCard]
  refine (Finset.sum_le_sum fun y _ => this y).trans ?_
  simp [mul_assoc]


theorem tM_ge (n m : ℕ) :
    n * m * 2 ^ n ≤ n * m * max 1 (2 ^ (n - m)) * 2 ^ m := by
  rcases le_or_gt m n with h | h
  · have : max 1 (2 ^ (n - m)) = 2 ^ (n - m) := max_eq_right (Nat.one_le_two_pow)
    have h2 : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [this, h2]; exact le_of_eq (by ring)
  · have h1 : n - m = 0 := by omega
    rw [h1]
    simp only [pow_zero, max_self, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h.le)

theorem choose_term (N M t : ℕ) (hM : 0 < M) (ht : 0 < t) (nm : ℕ) (hnm : 12 ≤ nm)
    (htM : nm * N ≤ t * M) :
    ((N.choose t : ℕ) : ℝ) / (M : ℝ) ^ t ≤ (1 / 4 : ℝ) ^ t := by
  have h1 : ((N.choose t : ℕ) : ℝ) ≤ (N : ℝ) ^ t / (t.factorial : ℝ) := Nat.choose_le_pow_div t N
  have h2 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp _ (by positivity) t
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have h3 : Real.exp (t : ℝ) ≤ 3 ^ t := by
    have : Real.exp (t : ℝ) = Real.exp 1 ^ t := by rw [← Real.exp_nat_mul]; simp
    rw [this]; exact pow_le_pow_left₀ (Real.exp_pos _).le he t
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfac : (0 : ℝ) < t.factorial := by exact_mod_cast t.factorial_pos
  have h4 : (1 : ℝ) / (t.factorial : ℝ) ≤ 3 ^ t / (t : ℝ) ^ t := by
    rw [div_le_div_iff₀ hfac (by positivity)]
    rw [div_le_iff₀ hfac] at h2
    have := mul_le_mul_of_nonneg_right h3 hfac.le
    linarith
  have hx : 3 * (N : ℝ) / ((M : ℝ) * t) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (nm : ℝ) * N ≤ t * M := by exact_mod_cast htM
    have h12 : (12 : ℝ) ≤ nm := by exact_mod_cast hnm
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith
  calc ((N.choose t : ℕ) : ℝ) / (M : ℝ) ^ t
      ≤ ((N : ℝ) ^ t / (t.factorial : ℝ)) / (M : ℝ) ^ t := by gcongr
    _ = (N : ℝ) ^ t * (1 / (t.factorial : ℝ)) / (M : ℝ) ^ t := by ring
    _ ≤ (N : ℝ) ^ t * (3 ^ t / (t : ℝ) ^ t) / (M : ℝ) ^ t := by gcongr
    _ = (3 * (N : ℝ) / ((M : ℝ) * t)) ^ t := by
        rw [div_pow, mul_pow, mul_pow]; field_simp
    _ ≤ (1 / 4 : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hx t


theorem main_bound (n m : ℕ) (hn : 12 ≤ n) :
    ((Finset.univ.filter fun R : (Fin n → Bool) → (Fin m → Bool) =>
          ∃ y : Fin m → Bool,
            n * m * max 1 (2 ^ (n - m)) ≤ (Finset.univ.filter fun x => R x = y).card).card : ℝ) /
        (Fintype.card ((Fin n → Bool) → (Fin m → Bool)) : ℝ) ≤ (2 : ℝ) ^ (-((1 : ℝ) * n * m)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hle := Finset.card_filter_le (Finset.univ : Finset ((Fin n → Bool) → (Fin 0 → Bool)))
      (fun R : (Fin n → Bool) → (Fin 0 → Bool) => ∃ y : Fin 0 → Bool,
        n * 0 * max 1 (2 ^ (n - 0)) ≤ (Finset.univ.filter fun x => R x = y).card)
    have hpos : (0 : ℝ) < (Fintype.card ((Fin n → Bool) → (Fin 0 → Bool)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    simp only [Nat.mul_zero, Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
    rw [Finset.card_univ] at hle
    exact_mod_cast hle
  · set t := n * m * max 1 (2 ^ (n - m)) with ht
    have hnm : 12 ≤ n * m := by nlinarith
    have htpos : 0 < t := by
      have : 1 ≤ max 1 (2 ^ (n - m)) := le_max_left _ _
      rw [ht]; positivity
    have hnmt : n * m ≤ t := by
      rw [ht]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hcard := card_bad_le (α := Fin n → Bool) (β := Fin m → Bool) t
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ] at hcard ⊢
    set N := 2 ^ n with hN
    set M := 2 ^ m with hM
    have hMpos : 0 < M := by positivity
    have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
    have hMNr : (0 : ℝ) < (M : ℝ) ^ N := by positivity
    have htM : n * m * N ≤ t * M := tM_ge n m
    have hpow : (2 : ℝ) ^ (-((1 : ℝ) * n * m)) = ((2 : ℝ) ^ (n * m))⁻¹ := by
      rw [show -((1 : ℝ) * n * m) = -((n * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
    rw [hpow]
    rcases le_or_gt t N with hle | hlt
    · have hB : ((#{R : (Fin n → Bool) → (Fin m → Bool) | ∃ y, t ≤ #{x | R x = y}} : ℕ) : ℝ) ≤
          (M : ℝ) * (N.choose t : ℕ) * (M : ℝ) ^ (N - t) := by exact_mod_cast hcard
      have hMN : (M : ℝ) ^ N = (M : ℝ) ^ t * (M : ℝ) ^ (N - t) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      have hCt := choose_term N M t hMpos htpos (n * m) hnm htM
      have hfin : (M : ℝ) * (1 / 4 : ℝ) ^ t ≤ ((2 : ℝ) ^ (n * m))⁻¹ := by
        have h1 : M * 2 ^ (n * m) ≤ 4 ^ t := by
          have h4 : ∀ s : ℕ, (4 : ℕ) ^ s = 2 ^ (2 * s) := fun s => by rw [pow_mul]; norm_num
          rw [h4 t, hM, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        have h1' : (M : ℝ) * 2 ^ (n * m) ≤ 4 ^ t := by exact_mod_cast h1
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
          le_div_iff₀ (by positivity)]
        exact h1'
      push_cast
      calc _ ≤ ((M : ℝ) * (N.choose t : ℕ) * (M : ℝ) ^ (N - t)) / ((M : ℝ) ^ t * (M : ℝ) ^ (N - t)) := by
            rw [hMN]; gcongr
        _ = (M : ℝ) * (((N.choose t : ℕ) : ℝ) / (M : ℝ) ^ t) := by
            have : (0 : ℝ) < (M : ℝ) ^ (N - t) := by positivity
            field_simp
        _ ≤ (M : ℝ) * (1 / 4 : ℝ) ^ t := by gcongr
        _ ≤ _ := hfin
    · have hc : N.choose t = 0 := Nat.choose_eq_zero_of_lt hlt
      have hz : #{R : (Fin n → Bool) → (Fin m → Bool) | ∃ y, t ≤ #{x | R x = y}} = 0 :=
        Nat.eq_zero_of_le_zero (by rwa [hc, mul_zero, zero_mul] at hcard)
      rw [hz]; simp

end NearOptOWF.Dev.MaxLoad

namespace NearOptOWF

theorem chk_max_load_random_function :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n →
      ((Finset.univ.filter fun R : (Fin n → Bool) → (Fin m → Bool) =>
          ∃ y : Fin m → Bool,
            n * m * max 1 (2 ^ (n - m)) ≤ (Finset.univ.filter fun x => R x = y).card).card : ℝ) /
        (Fintype.card ((Fin n → Bool) → (Fin m → Bool)) : ℝ) ≤ (2 : ℝ) ^ (-(c * n * m)) :=
  ⟨1, one_pos, 12, fun n m hn => Dev.MaxLoad.main_bound n m hn⟩

end NearOptOWF
end

theorem solution : type_of% @NearOptOWF.chk_max_load_random_function := @NearOptOWF.chk_max_load_random_function
