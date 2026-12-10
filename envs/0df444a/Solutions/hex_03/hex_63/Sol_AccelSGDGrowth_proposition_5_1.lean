-- Prove2me | solution 1 for AccelSGDGrowth.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:28:23.451341+00:00
-- url     : https://prove2.me/submissions/52cf40c2-6154-44ea-8db1-e1aff9e4ce04

import Mathlib
import Definitions.hex_89.hex_f9.Def_AccelSGDGrowth_scheduleR
import Definitions.hex_b7.hex_f1.Def_AccelSGDGrowth_totalWeight

namespace AccelSGDGrowthProp51

open AccelSGDGrowth

private lemma phase1_induction {γ₁ γ₃ γ₄ : ℝ} {e : ℕ → ℝ} {k₁ : ℕ}
    (hγ₁ : 0 < γ₁) (hγ₁₄ : γ₁ ≤ γ₄)
    (n : ℕ)
    (hrec : ∀ t : ℕ, k₁ ≤ t → t < k₁ + n →
      e (t + 1) ≤ (1 - γ₁ / γ₄) * e t + γ₃ / γ₄ ^ 2) :
    e (k₁ + n) ≤ (1 - γ₁ / γ₄) ^ n * e k₁ +
      γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ n) := by
  have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
  have hq_nn : 0 ≤ 1 - γ₁ / γ₄ := sub_nonneg.mpr ((div_le_one hγ₄).mpr hγ₁₄)
  induction n with
  | zero => simp
  | succ m ih =>
    have ihm := ih (fun t ht1 ht2 => hrec t ht1 (by omega))
    have hstep := hrec (k₁ + m) (by omega) (by omega)
    have hmul : (1 - γ₁ / γ₄) * e (k₁ + m) ≤
        (1 - γ₁ / γ₄) * ((1 - γ₁ / γ₄) ^ m * e k₁ +
          γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ m)) :=
      mul_le_mul_of_nonneg_left ihm hq_nn
    have halg : (1 - γ₁ / γ₄) * ((1 - γ₁ / γ₄) ^ m * e k₁ +
          γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ m)) + γ₃ / γ₄ ^ 2 =
        (1 - γ₁ / γ₄) ^ (m + 1) * e k₁ +
          γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ (m + 1)) := by
      have h1q : γ₃ / (γ₁ * γ₄) * (γ₁ / γ₄) = γ₃ / γ₄ ^ 2 := by
        field_simp [hγ₁.ne', hγ₄.ne']
      rw [← h1q, pow_succ']
      ring
    calc e (k₁ + (m + 1)) = e (k₁ + m + 1) := by rw [add_assoc]
      _ ≤ (1 - γ₁ / γ₄) * e (k₁ + m) + γ₃ / γ₄ ^ 2 := hstep
      _ ≤ _ := by linarith

private lemma one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(x * (n : ℝ))) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have h2 : (1 - x) ^ n ≤ (Real.exp (-x)) ^ n :=
    pow_le_pow_left₀ (by linarith) h1 n
  rw [← Real.exp_nat_mul] at h2
  convert h2 using 2
  ring

private lemma harmonic_le_log_add_one (k : ℕ) (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 1 k, (1 : ℝ) / (t : ℝ) ≤ Real.log k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp
    · have hm1 : 1 ≤ m := hm_pos
      have ihm := ih hm1
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm1_r : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_r hm1_r
        have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) := by
          have h := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
          have heq : -(1 / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hm1_r.ne']; ring
          linarith
        have hlog := Real.log_le_log hpos hexp
        rw [Real.log_div hm_r.ne' hm1_r.ne', Real.log_exp] at hlog
        linarith
      linarith

theorem proposition_5_1_impl :
    (∀ (γ₁ γ₂ γ₃ γ₄ α : ℝ) (e s : ℕ → ℝ) (k₁ k : ℕ),
      0 < γ₁ → γ₁ ≤ γ₄ → 0 ≤ γ₂ → 0 ≤ γ₃ → 0 < α → 1 ≤ k₁ → k₁ ≤ k → α * (k : ℝ) < γ₄ →
      (∀ t : ℕ, k₁ ≤ t → t ≤ k + 1 → 0 ≤ e t) → (∀ t : ℕ, k₁ ≤ t → t ≤ k → 0 ≤ s t) →
      (∀ t : ℕ, k₁ ≤ t → t ≤ k →
        e (t + 1) ≤ (1 - γ₁ * (1 / γ₄)) * e t - γ₂ * (1 / γ₄) * s t + γ₃ * (1 / γ₄) ^ 2) →
      γ₂ / γ₄ * s k ≤ (1 - γ₁ / γ₄) ^ (k - k₁ + 1) * e k₁ + γ₃ / (γ₁ * γ₄) ∧
      γ₂ / γ₄ * s k ≤
        e k₁ * Real.exp (-(γ₁ * ((k - k₁ + 1 : ℕ) : ℝ) / γ₄)) + γ₃ / (γ₁ * α * (k : ℝ))) ∧
    (∀ (γ₁ γ₂ γ₃ : ℝ) (e s : ℕ → ℝ) (K k : ℕ),
      0 < γ₁ → 0 ≤ γ₂ → 0 ≤ γ₃ → 1 ≤ K → K ≤ k →
      (∀ t : ℕ, K ≤ t → t ≤ k + 1 → 0 ≤ e t) → (∀ t : ℕ, K ≤ t → t ≤ k → 0 ≤ s t) →
      (∀ t : ℕ, K ≤ t → t ≤ k →
        e (t + 1) ≤ (1 - γ₁ * (1 / (γ₁ * t))) * e t - γ₂ * (1 / (γ₁ * t)) * s t +
          γ₃ * (1 / (γ₁ * t)) ^ 2) →
      γ₂ * ∑ t ∈ Finset.Icc K k, s t ≤
        γ₁ * ((K : ℝ) - 1) * e K + γ₃ / γ₁ * (Real.log k + 1)) ∧
    (∀ (γ₁ γ₂ γ₃ γ₄ α : ℝ) (e s : ℕ → ℝ),
      0 < γ₁ → γ₁ ≤ γ₄ → 0 ≤ γ₂ → 0 ≤ γ₃ → 0 < α →
      (∀ t : ℕ, 1 ≤ t → 0 ≤ e t) → (∀ t : ℕ, 1 ≤ t → 0 ≤ s t) →
      (∀ t : ℕ, 1 ≤ t →
        e (t + 1) ≤ (1 - γ₁ * scheduleR γ₁ γ₄ α t) * e t - γ₂ * scheduleR γ₁ γ₄ α t * s t +
          γ₃ * scheduleR γ₁ γ₄ α t ^ 2) →
      ∀ k : ℕ, ⌈γ₄ / α⌉₊ ≤ k →
        totalWeight γ₄ α k = (k : ℝ) - (⌈γ₄ / α⌉₊ : ℝ) + 1 ∧
        γ₂ * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t ≤
          γ₁ * γ₄ * e ⌈γ₄ / α⌉₊ / α + γ₃ * (Real.log k + 1) / γ₁ ∧
        e ⌈γ₄ / α⌉₊ ≤
          e 1 * Real.exp (-(γ₁ * ((⌈γ₄ / α⌉₊ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄) ∧
        γ₂ / totalWeight γ₄ α k * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t ≤
          γ₁ * γ₄ / (((k : ℝ) - (⌈γ₄ / α⌉₊ : ℝ) + 1) * α) *
              (e 1 * Real.exp (-(γ₁ * ((⌈γ₄ / α⌉₊ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄)) +
            γ₃ * (Real.log k + 1) / (((k : ℝ) - (⌈γ₄ / α⌉₊ : ℝ) + 1) * γ₁)) := by
  have hpart1 : ∀ (γ₁ γ₂ γ₃ γ₄ α : ℝ) (e s : ℕ → ℝ) (k₁ k : ℕ),
      0 < γ₁ → γ₁ ≤ γ₄ → 0 ≤ γ₂ → 0 ≤ γ₃ → 0 < α → 1 ≤ k₁ → k₁ ≤ k → α * (k : ℝ) < γ₄ →
      (∀ t : ℕ, k₁ ≤ t → t ≤ k + 1 → 0 ≤ e t) → (∀ t : ℕ, k₁ ≤ t → t ≤ k → 0 ≤ s t) →
      (∀ t : ℕ, k₁ ≤ t → t ≤ k →
        e (t + 1) ≤ (1 - γ₁ * (1 / γ₄)) * e t - γ₂ * (1 / γ₄) * s t + γ₃ * (1 / γ₄) ^ 2) →
      γ₂ / γ₄ * s k ≤ (1 - γ₁ / γ₄) ^ (k - k₁ + 1) * e k₁ + γ₃ / (γ₁ * γ₄) ∧
      γ₂ / γ₄ * s k ≤
        e k₁ * Real.exp (-(γ₁ * ((k - k₁ + 1 : ℕ) : ℝ) / γ₄)) + γ₃ / (γ₁ * α * (k : ℝ)) := by
    intro γ₁ γ₂ γ₃ γ₄ α e s k₁ k hγ₁ hγ₁₄ hγ₂ hγ₃ hα hk₁ hk₁k hαk he hs hrec
    have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
    have hq_nn : 0 ≤ 1 - γ₁ / γ₄ := sub_nonneg.mpr ((div_le_one hγ₄).mpr hγ₁₄)
    have hek : e k ≤ (1 - γ₁ / γ₄) ^ (k - k₁) * e k₁ +
        γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ (k - k₁)) := by
      have h := phase1_induction hγ₁ hγ₁₄ (k - k₁) (e := e) (k₁ := k₁) fun t ht1 ht2 => by
        have htk : t ≤ k := by omega
        have hr := hrec t ht1 htk
        have hst : 0 ≤ γ₂ * (1 / γ₄) * s t := mul_nonneg (mul_nonneg hγ₂ (by positivity)) (hs t ht1 htk)
        have h1 : γ₁ * (1 / γ₄) = γ₁ / γ₄ := by ring
        have h2 : γ₃ * (1 / γ₄) ^ 2 = γ₃ / γ₄ ^ 2 := by ring
        rw [h1, h2] at hr
        linarith
      rwa [Nat.add_sub_cancel' hk₁k] at h
    have hlast := hrec k hk₁k le_rfl
    have hek1_nn : 0 ≤ e (k + 1) := he (k + 1) (by omega) le_rfl
    have hmul : (1 - γ₁ / γ₄) * e k ≤
        (1 - γ₁ / γ₄) * ((1 - γ₁ / γ₄) ^ (k - k₁) * e k₁ +
          γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ (k - k₁))) :=
      mul_le_mul_of_nonneg_left hek hq_nn
    have halg : (1 - γ₁ / γ₄) * ((1 - γ₁ / γ₄) ^ (k - k₁) * e k₁ +
          γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ (k - k₁))) + γ₃ / γ₄ ^ 2 =
        (1 - γ₁ / γ₄) ^ (k - k₁ + 1) * e k₁ +
          γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ (k - k₁ + 1)) := by
      have h1q : γ₃ / (γ₁ * γ₄) * (γ₁ / γ₄) = γ₃ / γ₄ ^ 2 := by
        field_simp [hγ₁.ne', hγ₄.ne']
      rw [← h1q, pow_succ']
      ring
    have hqpow_nn : 0 ≤ (1 - γ₁ / γ₄) ^ (k - k₁ + 1) := pow_nonneg hq_nn _
    have hbound1 : γ₂ / γ₄ * s k ≤ (1 - γ₁ / γ₄) ^ (k - k₁ + 1) * e k₁ + γ₃ / (γ₁ * γ₄) := by
      have h1 : γ₂ / γ₄ * s k = γ₂ * (1 / γ₄) * s k := by ring
      have h2 : γ₁ * (1 / γ₄) = γ₁ / γ₄ := by ring
      have h3 : γ₃ * (1 / γ₄) ^ 2 = γ₃ / γ₄ ^ 2 := by ring
      rw [h2, h3] at hlast
      have h4 : γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ (k - k₁ + 1)) ≤ γ₃ / (γ₁ * γ₄) := by
        have hnn : 0 ≤ γ₃ / (γ₁ * γ₄) := by positivity
        nlinarith
      linarith
    refine ⟨hbound1, ?_⟩
    have hexp := one_sub_pow_le_exp ((div_le_one hγ₄).mpr hγ₁₄) (k - k₁ + 1)
    have hmul_exp : (1 - γ₁ / γ₄) ^ (k - k₁ + 1) * e k₁ ≤
        e k₁ * Real.exp (-(γ₁ * ((k - k₁ + 1 : ℕ) : ℝ) / γ₄)) := by
      have hek1 : 0 ≤ e k₁ := he k₁ le_rfl (by omega)
      have harg : -(γ₁ / γ₄ * ((k - k₁ + 1 : ℕ) : ℝ)) = -(γ₁ * ((k - k₁ + 1 : ℕ) : ℝ) / γ₄) := by ring
      rw [harg] at hexp
      nlinarith
    have hfrac : γ₃ / (γ₁ * γ₄) ≤ γ₃ / (γ₁ * α * (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < γ₁ * α * (k : ℝ) := by positivity
      have hden_le : γ₁ * α * (k : ℝ) ≤ γ₁ * γ₄ := by nlinarith
      exact div_le_div_of_nonneg_left hγ₃ hden_pos hden_le
    linarith
  have hpart2 : ∀ (γ₁ γ₂ γ₃ : ℝ) (e s : ℕ → ℝ) (K k : ℕ),
      0 < γ₁ → 0 ≤ γ₂ → 0 ≤ γ₃ → 1 ≤ K → K ≤ k →
      (∀ t : ℕ, K ≤ t → t ≤ k + 1 → 0 ≤ e t) → (∀ t : ℕ, K ≤ t → t ≤ k → 0 ≤ s t) →
      (∀ t : ℕ, K ≤ t → t ≤ k →
        e (t + 1) ≤ (1 - γ₁ * (1 / (γ₁ * t))) * e t - γ₂ * (1 / (γ₁ * t)) * s t +
          γ₃ * (1 / (γ₁ * t)) ^ 2) →
      γ₂ * ∑ t ∈ Finset.Icc K k, s t ≤
        γ₁ * ((K : ℝ) - 1) * e K + γ₃ / γ₁ * (Real.log k + 1) := by
    intro γ₁ γ₂ γ₃ e s K k hγ₁ hγ₂ hγ₃ hK hKk he hs hrec
    have hterm : ∀ t ∈ Finset.Icc K k,
        γ₂ * s t ≤ γ₁ * ((t : ℝ) - 1) * e t - γ₁ * (t : ℝ) * e (t + 1) +
          γ₃ / γ₁ * (1 / (t : ℝ)) := fun t ht => by
      have htK : K ≤ t := (Finset.mem_Icc.mp ht).1
      have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hγt : 0 < γ₁ * (t : ℝ) := mul_pos hγ₁ ht_pos
      have hr := mul_le_mul_of_nonneg_left (hrec t htK htk) hγt.le
      have h1 : γ₁ * (t : ℝ) * ((1 - γ₁ * (1 / (γ₁ * (t : ℝ)))) * e t -
          γ₂ * (1 / (γ₁ * (t : ℝ))) * s t + γ₃ * (1 / (γ₁ * (t : ℝ))) ^ 2) =
          γ₁ * ((t : ℝ) - 1) * e t - γ₂ * s t + γ₃ / γ₁ * (1 / (t : ℝ)) := by
        field_simp [hγ₁.ne', ht_pos.ne']
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have htel : ∀ m : ℕ, K ≤ m →
        ∑ t ∈ Finset.Icc K m, (γ₁ * ((t : ℝ) - 1) * e t - γ₁ * (t : ℝ) * e (t + 1)) =
        γ₁ * ((K : ℝ) - 1) * e K - γ₁ * (m : ℝ) * e (m + 1) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ n ih =>
        intro hKn1
        rcases eq_or_lt_of_le hKn1 with rfl | hlt
        · simp
        · have hKn : K ≤ n := by omega
          have hIcc : Finset.Icc K (n + 1) = insert (n + 1) (Finset.Icc K n) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hKn]
          push_cast; ring
    rw [htel k hKk] at hsum
    have hlast_nn : 0 ≤ γ₁ * (k : ℝ) * e (k + 1) :=
      mul_nonneg (mul_nonneg hγ₁.le (Nat.cast_nonneg k)) (he (k + 1) (by omega) le_rfl)
    have hharm : ∑ t ∈ Finset.Icc K k, (1 : ℝ) / (t : ℝ) ≤ Real.log k + 1 := by
      have hsub : Finset.Icc K k ⊆ Finset.Icc 1 k := fun t ht =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega, (Finset.mem_Icc.mp ht).2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => by positivity).trans
        (harmonic_le_log_add_one k (by omega))
    have hmul_harm : γ₃ / γ₁ * ∑ t ∈ Finset.Icc K k, (1 : ℝ) / (t : ℝ) ≤
        γ₃ / γ₁ * (Real.log k + 1) :=
      mul_le_mul_of_nonneg_left hharm (div_nonneg hγ₃ hγ₁.le)
    linarith
  refine ⟨hpart1, hpart2, ?_⟩
  intro γ₁ γ₂ γ₃ γ₄ α e s hγ₁ hγ₁₄ hγ₂ hγ₃ hα he hs hrec k hk₀k
  have hγ₄ : 0 < γ₄ := hγ₁.trans_le hγ₁₄
  set k₀ : ℕ := ⌈γ₄ / α⌉₊
  have hk₀_pos : 1 ≤ k₀ := by
    have : 0 < γ₄ / α := div_pos hγ₄ hα
    exact Nat.ceil_pos.mpr this
  have hge_iff : ∀ t : ℕ, γ₄ ≤ α * (t : ℝ) ↔ k₀ ≤ t := fun t => by
    rw [show k₀ = ⌈γ₄ / α⌉₊ from rfl, Nat.ceil_le, div_le_iff₀ hα, mul_comm]
  have hlt_iff : ∀ t : ℕ, α * (t : ℝ) < γ₄ ↔ t < k₀ := fun t => by
    rw [← not_le, hge_iff, not_le]
  have hk_not_lt : ¬ (α * (k : ℝ) < γ₄) := by rw [hlt_iff]; omega
  have hW_eq : ∀ t : ℕ, scheduleW γ₄ α k t = if k₀ ≤ t then 1 else 0 := fun t => by
    unfold scheduleW
    rw [if_neg hk_not_lt]
    by_cases ht : k₀ ≤ t
    · rw [if_pos ((hge_iff t).mpr ht), if_pos ht]
    · rw [if_neg (mt (hge_iff t).mp ht), if_neg ht]
  have htotal : totalWeight γ₄ α k = (k : ℝ) - (k₀ : ℝ) + 1 := by
    unfold totalWeight
    simp_rw [hW_eq]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 k).filter (fun t => k₀ ≤ t) = Finset.Icc k₀ k := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    have : (k + 1 - k₀ : ℕ) = (k - k₀) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_sub hk₀k, Nat.cast_one]
  have hsumW : ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t =
      ∑ t ∈ Finset.Icc k₀ k, s t := by
    simp_rw [hW_eq, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 k).filter (fun t => k₀ ≤ t) = Finset.Icc k₀ k := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
  have h59_raw := hpart2 γ₁ γ₂ γ₃ e s k₀ k hγ₁ hγ₂ hγ₃ hk₀_pos hk₀k
    (fun t ht _ => he t (by omega)) (fun t ht _ => hs t (by omega)) (fun t ht _ => by
      have hnt : ¬ (α * (t : ℝ) < γ₄) := by rw [hlt_iff]; omega
      have hr := hrec t (by omega)
      unfold scheduleR at hr
      rwa [if_neg hnt] at hr)
  have hk₀_sub_lt : (k₀ : ℝ) - 1 < γ₄ / α := by
    have := Nat.ceil_lt_add_one (div_nonneg hγ₄.le hα.le)
    linarith
  have h59 : γ₂ * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t ≤
      γ₁ * γ₄ * e k₀ / α + γ₃ * (Real.log k + 1) / γ₁ := by
    rw [hsumW]
    have h1 : γ₁ * ((k₀ : ℝ) - 1) * e k₀ ≤ γ₁ * γ₄ * e k₀ / α := by
      have hek0 : 0 ≤ e k₀ := he k₀ hk₀_pos
      have h2 : γ₁ * ((k₀ : ℝ) - 1) ≤ γ₁ * (γ₄ / α) := mul_le_mul_of_nonneg_left hk₀_sub_lt.le hγ₁.le
      calc γ₁ * ((k₀ : ℝ) - 1) * e k₀ ≤ γ₁ * (γ₄ / α) * e k₀ := mul_le_mul_of_nonneg_right h2 hek0
        _ = γ₁ * γ₄ * e k₀ / α := by ring
    have h2 : γ₃ / γ₁ * (Real.log k + 1) = γ₃ * (Real.log k + 1) / γ₁ := by ring
    linarith
  have h510 : e k₀ ≤ e 1 * Real.exp (-(γ₁ * ((k₀ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄) := by
    have hind := phase1_induction hγ₁ hγ₁₄ (k₀ - 1) (e := e) (k₁ := 1) fun t ht1 ht2 => by
      have hlt : α * (t : ℝ) < γ₄ := (hlt_iff t).mpr (by omega)
      have hr := hrec t ht1
      unfold scheduleR at hr
      rw [if_pos hlt] at hr
      have hst : 0 ≤ γ₂ * (1 / γ₄) * s t := mul_nonneg (mul_nonneg hγ₂ (by positivity)) (hs t ht1)
      have h1 : γ₁ * (1 / γ₄) = γ₁ / γ₄ := by ring
      have h2 : γ₃ * (1 / γ₄) ^ 2 = γ₃ / γ₄ ^ 2 := by ring
      rw [h1, h2] at hr
      linarith
    rw [Nat.add_sub_cancel' hk₀_pos] at hind
    have hq_nn : 0 ≤ 1 - γ₁ / γ₄ := sub_nonneg.mpr ((div_le_one hγ₄).mpr hγ₁₄)
    have hqpow_nn : 0 ≤ (1 - γ₁ / γ₄) ^ (k₀ - 1) := pow_nonneg hq_nn _
    have hexp := one_sub_pow_le_exp ((div_le_one hγ₄).mpr hγ₁₄) (k₀ - 1)
    have hcast : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by rw [Nat.cast_sub hk₀_pos, Nat.cast_one]
    rw [hcast] at hexp
    have harg : -(γ₁ / γ₄ * ((k₀ : ℝ) - 1)) = -(γ₁ * ((k₀ : ℝ) - 1) / γ₄) := by ring
    rw [harg] at hexp
    have he1 : 0 ≤ e 1 := he 1 le_rfl
    have hterm1 : (1 - γ₁ / γ₄) ^ (k₀ - 1) * e 1 ≤
        e 1 * Real.exp (-(γ₁ * ((k₀ : ℝ) - 1) / γ₄)) := by nlinarith
    have hterm2 : γ₃ / (γ₁ * γ₄) * (1 - (1 - γ₁ / γ₄) ^ (k₀ - 1)) ≤ γ₃ / (γ₁ * γ₄) := by
      have hnn : 0 ≤ γ₃ / (γ₁ * γ₄) := by positivity
      nlinarith
    linarith
  have h511 : γ₂ / totalWeight γ₄ α k * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t ≤
      γ₁ * γ₄ / (((k : ℝ) - (k₀ : ℝ) + 1) * α) *
          (e 1 * Real.exp (-(γ₁ * ((k₀ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄)) +
        γ₃ * (Real.log k + 1) / (((k : ℝ) - (k₀ : ℝ) + 1) * γ₁) := by
    have hW_pos : 0 < (k : ℝ) - (k₀ : ℝ) + 1 := by
      have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk₀k
      linarith
    have hcomb : γ₂ * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t ≤
        γ₁ * γ₄ / α * (e 1 * Real.exp (-(γ₁ * ((k₀ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄)) +
          γ₃ * (Real.log k + 1) / γ₁ := by
      have hmul := mul_le_mul_of_nonneg_left h510 (show 0 ≤ γ₁ * γ₄ / α by positivity)
      have heq : γ₁ * γ₄ / α * e k₀ = γ₁ * γ₄ * e k₀ / α := by ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hW_pos.le
    rw [htotal]
    calc γ₂ / ((k : ℝ) - (k₀ : ℝ) + 1) * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t
        = (γ₂ * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t) / ((k : ℝ) - (k₀ : ℝ) + 1) := by ring
      _ ≤ (γ₁ * γ₄ / α * (e 1 * Real.exp (-(γ₁ * ((k₀ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄)) +
            γ₃ * (Real.log k + 1) / γ₁) / ((k : ℝ) - (k₀ : ℝ) + 1) := hdiv
      _ = γ₁ * γ₄ / (((k : ℝ) - (k₀ : ℝ) + 1) * α) *
            (e 1 * Real.exp (-(γ₁ * ((k₀ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄)) +
          γ₃ * (Real.log k + 1) / (((k : ℝ) - (k₀ : ℝ) + 1) * γ₁) := by
        field_simp [hW_pos.ne', hα.ne', hγ₁.ne']
  exact ⟨htotal, h59, h510, h511⟩

end AccelSGDGrowthProp51

open AccelSGDGrowth

theorem solution :
    (∀ (γ₁ γ₂ γ₃ γ₄ α : ℝ) (e s : ℕ → ℝ) (k₁ k : ℕ),
      0 < γ₁ → γ₁ ≤ γ₄ → 0 ≤ γ₂ → 0 ≤ γ₃ → 0 < α → 1 ≤ k₁ → k₁ ≤ k → α * (k : ℝ) < γ₄ →
      (∀ t : ℕ, k₁ ≤ t → t ≤ k + 1 → 0 ≤ e t) → (∀ t : ℕ, k₁ ≤ t → t ≤ k → 0 ≤ s t) →
      (∀ t : ℕ, k₁ ≤ t → t ≤ k →
        e (t + 1) ≤ (1 - γ₁ * (1 / γ₄)) * e t - γ₂ * (1 / γ₄) * s t + γ₃ * (1 / γ₄) ^ 2) →
      γ₂ / γ₄ * s k ≤ (1 - γ₁ / γ₄) ^ (k - k₁ + 1) * e k₁ + γ₃ / (γ₁ * γ₄) ∧
      γ₂ / γ₄ * s k ≤
        e k₁ * Real.exp (-(γ₁ * ((k - k₁ + 1 : ℕ) : ℝ) / γ₄)) + γ₃ / (γ₁ * α * (k : ℝ))) ∧
    (∀ (γ₁ γ₂ γ₃ : ℝ) (e s : ℕ → ℝ) (K k : ℕ),
      0 < γ₁ → 0 ≤ γ₂ → 0 ≤ γ₃ → 1 ≤ K → K ≤ k →
      (∀ t : ℕ, K ≤ t → t ≤ k + 1 → 0 ≤ e t) → (∀ t : ℕ, K ≤ t → t ≤ k → 0 ≤ s t) →
      (∀ t : ℕ, K ≤ t → t ≤ k →
        e (t + 1) ≤ (1 - γ₁ * (1 / (γ₁ * t))) * e t - γ₂ * (1 / (γ₁ * t)) * s t +
          γ₃ * (1 / (γ₁ * t)) ^ 2) →
      γ₂ * ∑ t ∈ Finset.Icc K k, s t ≤
        γ₁ * ((K : ℝ) - 1) * e K + γ₃ / γ₁ * (Real.log k + 1)) ∧
    (∀ (γ₁ γ₂ γ₃ γ₄ α : ℝ) (e s : ℕ → ℝ),
      0 < γ₁ → γ₁ ≤ γ₄ → 0 ≤ γ₂ → 0 ≤ γ₃ → 0 < α →
      (∀ t : ℕ, 1 ≤ t → 0 ≤ e t) → (∀ t : ℕ, 1 ≤ t → 0 ≤ s t) →
      (∀ t : ℕ, 1 ≤ t →
        e (t + 1) ≤ (1 - γ₁ * scheduleR γ₁ γ₄ α t) * e t - γ₂ * scheduleR γ₁ γ₄ α t * s t +
          γ₃ * scheduleR γ₁ γ₄ α t ^ 2) →
      ∀ k : ℕ, ⌈γ₄ / α⌉₊ ≤ k →
        totalWeight γ₄ α k = (k : ℝ) - (⌈γ₄ / α⌉₊ : ℝ) + 1 ∧
        γ₂ * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t ≤
          γ₁ * γ₄ * e ⌈γ₄ / α⌉₊ / α + γ₃ * (Real.log k + 1) / γ₁ ∧
        e ⌈γ₄ / α⌉₊ ≤
          e 1 * Real.exp (-(γ₁ * ((⌈γ₄ / α⌉₊ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄) ∧
        γ₂ / totalWeight γ₄ α k * ∑ t ∈ Finset.Icc 1 k, scheduleW γ₄ α k t * s t ≤
          γ₁ * γ₄ / (((k : ℝ) - (⌈γ₄ / α⌉₊ : ℝ) + 1) * α) *
              (e 1 * Real.exp (-(γ₁ * ((⌈γ₄ / α⌉₊ : ℝ) - 1) / γ₄)) + γ₃ / (γ₁ * γ₄)) +
            γ₃ * (Real.log k + 1) / (((k : ℝ) - (⌈γ₄ / α⌉₊ : ℝ) + 1) * γ₁)) :=
  AccelSGDGrowthProp51.proposition_5_1_impl
