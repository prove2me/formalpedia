-- Prove2me | solution 1 for Young.Hybrid.bilBound_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:23:46.381642+00:00
-- url     : https://prove2.me/submissions/8ead0378-2c81-44b5-9fa9-018bd09b5216

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_ea.hex_5b.Def_Young_Hybrid_BilBlocks
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Theorems.hex_a8.hex_9a.Thm_Young_Hybrid_BetaOK_exists_bound
import Theorems.hex_cc.hex_77.Thm_Young_Hybrid_BetaOK_integrable_sq
import Theorems.hex_ff.hex_10.Thm_Young_Hybrid_BetaOK_mul
import Theorems.hex_74.hex_b7.Thm_Young_Hybrid_bnrm_nonneg
import Theorems.hex_69.hex_62.Thm_Young_Hybrid_bnrm_sq
import Theorems.hex_d9.hex_2e.Thm_Young_Hybrid_integrable_outer_pair
import Theorems.hex_0e.hex_cb.Thm_Young_Hybrid_integrable_pair
import Theorems.hex_46.hex_ed.Thm_Young_Hybrid_sum_hat
import Mathlib

set_option maxHeartbeats 10000000

/-!
# Localizing a bilinear bound to `t`-blocks (Theorem 1.5, stage E2)

If `K(j₁, t₁, j₂, t₂) = 0` for `|t₁ - t₂| > 2T'`, then a bilinear bound for coefficients supported
on blocks `[(m-1)T', (m+1)T']` with `|m₁ - m₂| ≤ 4` gives one for all coefficients, with a factor 9
(`bilBound_of_blocks`). The blocks come from the hat functions `hat T' m`, which form a partition of
unity.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid



theorem continuous_hat (T' : ℝ) (m : ℤ) : Continuous (hat T' m) := by
  unfold hat; fun_prop

theorem hat_nonneg (T' : ℝ) (m : ℤ) (t : ℝ) : 0 ≤ hat T' m t := le_max_left _ _

theorem hat_le_one (T' : ℝ) (m : ℤ) (t : ℝ) : hat T' m t ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (t / T' - m)])

theorem hat_eq_zero {T' : ℝ} (hT : 0 < T') {m : ℤ} {t : ℝ} (ht : t ∉ Set.Icc ((m - 1) * T') ((m + 1) * T')) :
    hat T' m t = 0 := by
  unfold hat
  refine max_eq_left ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  have h1 : 1 ≤ |t / T' - m| := by
    rcases ht with h | h
    · have : t / T' < m - 1 := by rw [div_lt_iff₀ hT]; linarith
      rw [abs_of_neg (by linarith)]; linarith
    · have : m + 1 < t / T' := by rw [lt_div_iff₀ hT]; linarith
      rw [abs_of_pos (by linarith)]; linarith
  linarith



theorem sum_hat_le_one {T' : ℝ} (hT : 0 < T') (t : ℝ) (A : Finset ℤ) :
    ∑ m ∈ A, hat T' m t ≤ 1 := by
  classical
  have h := sum_hat hT t (A := A ∪ {⌊t / T'⌋, ⌊t / T'⌋ + 1}) (by simp) (by simp)
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun m _ _ ↦ hat_nonneg _ _ _

theorem sum_hat_sq_le_one {T' : ℝ} (hT : 0 < T') (t : ℝ) (A : Finset ℤ) :
    ∑ m ∈ A, hat T' m t ^ 2 ≤ 1 :=
  (sum_le_sum fun m _ ↦ by
    have h0 := hat_nonneg T' m t
    have h1 := hat_le_one T' m t
    nlinarith).trans (sum_hat_le_one hT t A)

variable {ι ι₁ ι₂ : Type*}



variable {J₁ : Finset ι₁} {J₂ : Finset ι₂}

theorem bilForm_congr_left {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {β₁ β₁' : ι₁ → ℝ → ℂ} (β₂ : ι₂ → ℝ → ℂ)
    (h : ∀ j ∈ J₁, ∀ t, β₁ j t = β₁' j t) :
    bilForm J₁ J₂ K β₁ β₂ = bilForm J₁ J₂ K β₁' β₂ := by
  unfold bilForm
  exact sum_congr rfl fun j₁ hj ↦ by simp only [h j₁ hj]

theorem bilForm_congr_right {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (β₁ : ι₁ → ℝ → ℂ) {β₂ β₂' : ι₂ → ℝ → ℂ}
    (h : ∀ j ∈ J₂, ∀ t, β₂ j t = β₂' j t) :
    bilForm J₁ J₂ K β₁ β₂ = bilForm J₁ J₂ K β₁ β₂' := by
  unfold bilForm
  exact sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ hj ↦ by simp only [h j₂ hj]

theorem bilForm_sum_left {α : Type*} (A : Finset α) {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : KCont K)
    {β : α → ι₁ → ℝ → ℂ} (hβ : ∀ a, BetaOK (β a)) {β₂ : ι₂ → ℝ → ℂ} (h₂ : BetaOK β₂) :
    bilForm J₁ J₂ K (fun j t ↦ ∑ a ∈ A, β a j t) β₂ = ∑ a ∈ A, bilForm J₁ J₂ K (β a) β₂ := by
  unfold bilForm
  have step : ∀ j₁ j₂, ∫ t₁, ∫ t₂, conj (∑ a ∈ A, β a j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ =
      ∑ a ∈ A, ∫ t₁, ∫ t₂, conj (β a j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ := by
    intro j₁ j₂
    have inner : ∀ t₁, ∫ t₂, conj (∑ a ∈ A, β a j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ =
      ∑ a ∈ A, ∫ t₂, conj (β a j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂ := by
      intro t₁
      rw [← integral_finsetSum _ fun a _ ↦ integrable_pair (hβ a) h₂ j₁ j₂ t₁
        ((hK j₁ j₂).comp (continuous_const.prodMk continuous_id))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
      simp only [map_sum, sum_mul]
    simp_rw [inner]
    exact integral_finsetSum _ fun a _ ↦ integrable_outer_pair (hβ a) h₂ hK j₁ j₂
  simp_rw [step]
  exact (sum_congr rfl fun j₁ _ ↦ sum_comm).trans sum_comm

theorem bilForm_sum_right {α : Type*} (A : Finset α) {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : KCont K)
    {β₁ : ι₁ → ℝ → ℂ} (h₁ : BetaOK β₁) {β : α → ι₂ → ℝ → ℂ} (hβ : ∀ a, BetaOK (β a)) :
    bilForm J₁ J₂ K β₁ (fun j t ↦ ∑ a ∈ A, β a j t) = ∑ a ∈ A, bilForm J₁ J₂ K β₁ (β a) := by
  unfold bilForm
  have step : ∀ j₁ j₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * (∑ a ∈ A, β a j₂ t₂) * K j₁ t₁ j₂ t₂ =
      ∑ a ∈ A, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β a j₂ t₂ * K j₁ t₁ j₂ t₂ := by
    intro j₁ j₂
    have inner : ∀ t₁, ∫ t₂, conj (β₁ j₁ t₁) * (∑ a ∈ A, β a j₂ t₂) * K j₁ t₁ j₂ t₂ =
        ∑ a ∈ A, ∫ t₂, conj (β₁ j₁ t₁) * β a j₂ t₂ * K j₁ t₁ j₂ t₂ := by
      intro t₁
      rw [← integral_finsetSum _ fun a _ ↦ integrable_pair h₁ (hβ a) j₁ j₂ t₁
        ((hK j₁ j₂).comp (continuous_const.prodMk continuous_id))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t₂ ↦ ?_)
      simp only [mul_sum, sum_mul]
    simp_rw [inner]
    exact integral_finsetSum _ fun a _ ↦ integrable_outer_pair h₁ (hβ a) hK j₁ j₂
  simp_rw [step]
  exact (sum_congr rfl fun j₁ _ ↦ sum_comm).trans sum_comm



theorem BetaOK.hat {β : ι → ℝ → ℂ} (h : BetaOK β) {T' : ℝ} (hT : 0 < T') (m : ℤ) :
    BetaIn (blk T' m) fun j t ↦ β j t * (hat T' m t : ℂ) :=
  ⟨h.mul fun _ ↦ Complex.continuous_ofReal.comp (continuous_hat T' m), fun j t ht ↦ by
    simp only; rw [hat_eq_zero hT ht, Complex.ofReal_zero, mul_zero]⟩

theorem sum_bnrm_hat_sq {J : Finset ι} {β : ι → ℝ → ℂ} (h : BetaOK β) {T' : ℝ} (hT : 0 < T')
    (A : Finset ℤ) : ∑ m ∈ A, bnrm J (fun j t ↦ β j t * (hat T' m t : ℂ)) ^ 2 ≤ bnrm J β ^ 2 := by
  simp only [bnrm_sq]
  rw [sum_comm]
  refine sum_le_sum fun j _ ↦ ?_
  have hi : ∀ m, Integrable fun t ↦ ‖β j t * (hat T' m t : ℂ)‖ ^ 2 := fun m ↦
    ((h.mul fun _ ↦ Complex.continuous_ofReal.comp (continuous_hat T' m))).integrable_sq j
  rw [← integral_finsetSum _ fun m _ ↦ hi m]
  refine integral_mono (integrable_finsetSum _ fun m _ ↦ hi m) (h.integrable_sq j) fun t ↦ ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_sum]
  have := sum_hat_sq_le_one hT t A
  calc ‖β j t‖ ^ 2 * ∑ m ∈ A, hat T' m t ^ 2 ≤ ‖β j t‖ ^ 2 * 1 := by gcongr
    _ = _ := mul_one _

theorem bilForm_far {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} {T' : ℝ} (hT : 0 < T')
    (hvan : ∀ j₁ t₁ j₂ t₂, 2 * T' < |t₁ - t₂| → K j₁ t₁ j₂ t₂ = 0) {m₁ m₂ : ℤ}
    (hm : 4 < |m₁ - m₂|) (β₁ : ι₁ → ℝ → ℂ) (β₂ : ι₂ → ℝ → ℂ) :
    bilForm J₁ J₂ K (fun j t ↦ β₁ j t * (hat T' m₁ t : ℂ)) (fun j t ↦ β₂ j t * (hat T' m₂ t : ℂ)) =
      0 := by
  unfold bilForm
  refine sum_eq_zero fun j₁ _ ↦ sum_eq_zero fun j₂ _ ↦ ?_
  have hz : ∀ t₁ t₂, conj (β₁ j₁ t₁ * (hat T' m₁ t₁ : ℂ)) * (β₂ j₂ t₂ * (hat T' m₂ t₂ : ℂ)) *
      K j₁ t₁ j₂ t₂ = 0 := by
    intro t₁ t₂
    by_cases h1 : t₁ ∈ blk T' m₁
    · by_cases h2 : t₂ ∈ blk T' m₂
      · rw [hvan j₁ t₁ j₂ t₂ ?_, mul_zero]
        unfold blk at h1 h2
        rw [Set.mem_Icc] at h1 h2
        have hm' : 5 ≤ m₁ - m₂ ∨ 5 ≤ m₂ - m₁ := by
          rcases le_or_gt 0 (m₁ - m₂) with h | h
          · rw [abs_of_nonneg h] at hm; left; omega
          · rw [abs_of_neg h] at hm; right; omega
        rcases hm' with h | h
        · have : (5 : ℝ) ≤ m₁ - m₂ := by exact_mod_cast h
          have : 3 * T' ≤ t₁ - t₂ := by nlinarith
          rw [abs_of_pos (by linarith)]; linarith
        · have : (5 : ℝ) ≤ m₂ - m₁ := by exact_mod_cast h
          have : 3 * T' ≤ t₂ - t₁ := by nlinarith
          rw [abs_of_neg (by linarith)]; linarith
      · rw [hat_eq_zero hT h2]; simp
    · rw [hat_eq_zero hT h1]; simp
  simp only [hz, integral_zero]



end Young.Hybrid



set_option maxHeartbeats 10000000
open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂}

/-- **Localizing to blocks.** -/
theorem solution {K : ι₁ → ℝ → ι₂ → ℝ → ℂ} (hK : KCont K) {T' : ℝ} (hT : 0 < T')
    (hvan : ∀ j₁ t₁ j₂ t₂, 2 * T' < |t₁ - t₂| → K j₁ t₁ j₂ t₂ = 0) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m₁ m₂ : ℤ, |m₁ - m₂| ≤ 4 → BilBound J₁ J₂ (blk T' m₁) (blk T' m₂) K B)
    (S₁ S₂ : Set ℝ) : BilBound J₁ J₂ S₁ S₂ K (9 * B) := by
  classical
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  obtain ⟨R₁, hR₁0, hR₁⟩ := h₁.exists_bound J₁
  obtain ⟨R₂, hR₂0, hR₂⟩ := h₂.exists_bound J₂
  set R := R₁ + R₂
  set M : ℤ := ⌈R / T'⌉ + 2
  set A : Finset ℤ := Icc (-M) M
  have hcov : ∀ t, |t| ≤ R → ⌊t / T'⌋ ∈ A ∧ ⌊t / T'⌋ + 1 ∈ A := by
    intro t ht
    have h1 : -(R / T') ≤ t / T' := by
      rw [neg_le, ← neg_div]; exact div_le_div_of_nonneg_right (by linarith [neg_abs_le t, le_abs_self t]) hT.le
    have h2 : t / T' ≤ R / T' := div_le_div_of_nonneg_right (le_trans (le_abs_self t) ht) hT.le
    have c1 : R / T' ≤ ⌈R / T'⌉ := Int.le_ceil _
    have f1 : (⌊t / T'⌋ : ℝ) ≤ t / T' := Int.floor_le _
    have f2 : t / T' < ⌊t / T'⌋ + 1 := Int.lt_floor_add_one _
    have e1 : -M ≤ ⌊t / T'⌋ := by
      have : (-(M : ℝ)) < ⌊t / T'⌋ + 1 := by push_cast [M]; linarith
      have : -M < ⌊t / T'⌋ + 1 := by exact_mod_cast this
      omega
    have e2 : ⌊t / T'⌋ + 1 ≤ M := by
      have : (⌊t / T'⌋ : ℝ) < M - 1 := by push_cast [M]; linarith
      have : ⌊t / T'⌋ < M - 1 := by exact_mod_cast this
      omega
    exact ⟨mem_Icc.2 ⟨e1, by omega⟩, mem_Icc.2 ⟨by omega, e2⟩⟩
  have hsum1 : ∀ t, |t| ≤ R → ∑ m ∈ A, (hat T' m t : ℂ) = 1 := fun t ht ↦ by
    obtain ⟨a1, a2⟩ := hcov t ht
    rw [← Complex.ofReal_sum, sum_hat hT t a1 a2, Complex.ofReal_one]
  have hd₁ : ∀ j ∈ J₁, ∀ t, β₁ j t = ∑ m ∈ A, β₁ j t * (hat T' m t : ℂ) := by
    intro j hj t
    rw [← mul_sum]
    by_cases ht : |t| ≤ R
    · rw [hsum1 t ht, mul_one]
    · rw [hR₁ j hj t (by linarith), zero_mul]
  have hd₂ : ∀ j ∈ J₂, ∀ t, β₂ j t = ∑ m ∈ A, β₂ j t * (hat T' m t : ℂ) := by
    intro j hj t
    rw [← mul_sum]
    by_cases ht : |t| ≤ R
    · rw [hsum1 t ht, mul_one]
    · rw [hR₂ j hj t (by linarith), zero_mul]
  have hb₁ : ∀ m, BetaOK fun j t ↦ β₁ j t * (hat T' m t : ℂ) := fun m ↦ (h₁.hat hT m).1
  have hb₂ : ∀ m, BetaOK fun j t ↦ β₂ j t * (hat T' m t : ℂ) := fun m ↦ (h₂.hat hT m).1
  have hs₁ : BetaOK fun j t ↦ ∑ m ∈ A, β₁ j t * (hat T' m t : ℂ) := fun j ↦
    ⟨continuous_finsetSum _ fun m _ ↦ (hb₁ m j).1,
      (h₁ j).2.mono fun t ht h0 ↦ ht (by simp only [h0, zero_mul, sum_const_zero])⟩
  have hs₂ : BetaOK fun j t ↦ ∑ m ∈ A, β₂ j t * (hat T' m t : ℂ) := fun j ↦
    ⟨continuous_finsetSum _ fun m _ ↦ (hb₂ m j).1,
      (h₂ j).2.mono fun t ht h0 ↦ ht (by simp only [h0, zero_mul, sum_const_zero])⟩
  rw [bilForm_congr_left β₂ hd₁, bilForm_congr_right _ hd₂, bilForm_sum_left A hK hb₁ hs₂,
    sum_congr rfl fun m₁ _ ↦ bilForm_sum_right A hK (hb₁ m₁) hb₂]
  set n₁ : ℤ → ℝ := fun m ↦ bnrm J₁ fun j t ↦ β₁ j t * (hat T' m t : ℂ)
  set n₂ : ℤ → ℝ := fun m ↦ bnrm J₂ fun j t ↦ β₂ j t * (hat T' m t : ℂ)
  set D := (A ×ˢ A).filter fun p : ℤ × ℤ ↦ |p.1 - p.2| ≤ 4
  have hterm : ∀ m₁ ∈ A, ∀ m₂ ∈ A, ‖bilForm J₁ J₂ K (fun j t ↦ β₁ j t * (hat T' m₁ t : ℂ))
      (fun j t ↦ β₂ j t * (hat T' m₂ t : ℂ))‖ ≤
        if |m₁ - m₂| ≤ 4 then B * (n₁ m₁ * n₂ m₂) else 0 := by
    intro m₁ _ m₂ _
    split_ifs with hm
    · rw [← mul_assoc]; exact h m₁ m₂ hm _ _ (h₁.hat hT m₁) (h₂.hat hT m₂)
    · rw [bilForm_far hT hvan (not_le.1 hm), norm_zero]
  have hcount : ∀ m₁ : ℤ, (A.filter fun m₂ ↦ |m₁ - m₂| ≤ 4).card ≤ 9 := by
    intro m₁
    calc (A.filter fun m₂ ↦ |m₁ - m₂| ≤ 4).card ≤ (Icc (m₁ - 4) (m₁ + 4)).card := by
          refine card_le_card fun m hm ↦ ?_
          rw [mem_filter] at hm
          rw [mem_Icc]; constructor <;> [skip; skip] <;> cases abs_le.1 hm.2 <;> omega
      _ = 9 := by rw [Int.card_Icc, show _ + 4 + 1 - (_ - 4) = (9 : ℤ) by ring]; rfl
  have hcount' : ∀ m₂ : ℤ, (A.filter fun m₁ ↦ |m₁ - m₂| ≤ 4).card ≤ 9 := by
    intro m₂
    calc (A.filter fun m₁ ↦ |m₁ - m₂| ≤ 4).card ≤ (Icc (m₂ - 4) (m₂ + 4)).card := by
          refine card_le_card fun m hm ↦ ?_
          rw [mem_filter] at hm
          rw [mem_Icc]; constructor <;> [skip; skip] <;> cases abs_le.1 hm.2 <;> omega
      _ = 9 := by rw [Int.card_Icc, show _ + 4 + 1 - (_ - 4) = (9 : ℤ) by ring]; rfl
  have hD₁ : ∑ p ∈ D, n₁ p.1 ^ 2 ≤ 9 * ∑ m ∈ A, n₁ m ^ 2 := by
    rw [sum_filter, sum_product, mul_sum]
    refine sum_le_sum fun m₁ _ ↦ ?_
    rw [← sum_filter]
    dsimp only
    rw [sum_const, nsmul_eq_mul]
    have := hcount m₁
    have : ((A.filter fun m₂ ↦ |m₁ - m₂| ≤ 4).card : ℝ) ≤ 9 := by exact_mod_cast this
    nlinarith [sq_nonneg (n₁ m₁)]
  have hD₂ : ∑ p ∈ D, n₂ p.2 ^ 2 ≤ 9 * ∑ m ∈ A, n₂ m ^ 2 := by
    rw [sum_filter, sum_product_right, mul_sum]
    refine sum_le_sum fun m₂ _ ↦ ?_
    rw [← sum_filter]
    dsimp only
    rw [sum_const, nsmul_eq_mul]
    have := hcount' m₂
    have : ((A.filter fun m₁ ↦ |m₁ - m₂| ≤ 4).card : ℝ) ≤ 9 := by exact_mod_cast this
    nlinarith [sq_nonneg (n₂ m₂)]
  have hA₁ := sum_bnrm_hat_sq (J := J₁) h₁ hT A
  have hA₂ := sum_bnrm_hat_sq (J := J₂) h₂ hT A
  calc ‖∑ m₁ ∈ A, ∑ m₂ ∈ A, bilForm J₁ J₂ K (fun j t ↦ β₁ j t * (hat T' m₁ t : ℂ))
        (fun j t ↦ β₂ j t * (hat T' m₂ t : ℂ))‖
      ≤ ∑ m₁ ∈ A, ∑ m₂ ∈ A, if |m₁ - m₂| ≤ 4 then B * (n₁ m₁ * n₂ m₂) else 0 :=
        (norm_sum_le _ _).trans (sum_le_sum fun m₁ h₁ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun m₂ h₂ ↦ hterm m₁ h₁ m₂ h₂))
    _ = B * ∑ p ∈ D, n₁ p.1 * n₂ p.2 := by
        rw [sum_filter, sum_product, mul_sum]
        refine sum_congr rfl fun m₁ _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun m₂ _ ↦ by split_ifs <;> simp
    _ ≤ B * (Real.sqrt (∑ p ∈ D, n₁ p.1 ^ 2) * Real.sqrt (∑ p ∈ D, n₂ p.2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hB
    _ ≤ B * (Real.sqrt (9 * bnrm J₁ β₁ ^ 2) * Real.sqrt (9 * bnrm J₂ β₂ ^ 2)) := by
        gcongr
        · exact hD₁.trans (by linarith)
        · exact hD₂.trans (by linarith)
    _ = 9 * B * bnrm J₁ β₁ * bnrm J₂ β₂ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq (bnrm_nonneg _ _),
          Real.sqrt_sq (bnrm_nonneg _ _), show Real.sqrt 9 = 3 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
