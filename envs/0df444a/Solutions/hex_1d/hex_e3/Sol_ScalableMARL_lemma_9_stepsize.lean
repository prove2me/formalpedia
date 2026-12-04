-- Prove2me | solution 1 for ScalableMARL.lemma_9_stepsize
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:57:48.892489+00:00
-- url     : https://prove2.me/submissions/8b0678ae-f8ce-43c5-ae51-0381a5df7523

import Mathlib
import Definitions.hex_fc.hex_18.Def_ScalableMARL_StepSizes

open ScalableMARL

namespace ScalableMARLAux

theorem step_le (c x : ℝ) (hc : 0 ≤ c) (hx : 0 < x) : 1 - c / x ≤ (x / (x + 1)) ^ c := by
  rw [Real.rpow_def_of_pos (by positivity)]
  have h1 : -(1 / x) ≤ Real.log (x / (x + 1)) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    have e : Real.log (x / (x + 1)) = - Real.log ((x + 1) / x) := by
      rw [← Real.log_inv, inv_div]
    have e2 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    rw [e]
    linarith
  have h2 : -(c / x) ≤ Real.log (x / (x + 1)) * c := by
    have h := mul_le_mul_of_nonneg_right h1 hc
    have e : -(1 / x) * c = -(c / x) := by ring
    linarith
  calc 1 - c / x ≤ Real.exp (-(c / x)) := by linarith [Real.add_one_le_exp (-(c / x))]
    _ ≤ _ := Real.exp_le_exp.mpr h2

theorem fac_bounds (σ h t₀ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hh0 : 0 < h) (hht : h ≤ t₀)
    (l : ℕ) : 0 ≤ 1 - h / (l + t₀) * σ ∧ 1 - h / (l + t₀) * σ ≤ 1 := by
  have ht0 : 0 < t₀ := lt_of_lt_of_le hh0 hht
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hx : 0 < (l : ℝ) + t₀ := by linarith
  have a0 : 0 ≤ h / (l + t₀) := by positivity
  have a : h / (l + t₀) ≤ 1 := by
    rw [div_le_one hx]
    linarith
  have b : h / (l + t₀) * σ ≤ 1 * 1 := mul_le_mul a hσ1.le hσ0.le zero_le_one
  have b0 : 0 ≤ h / (l + t₀) * σ := mul_nonneg a0 hσ0.le
  constructor <;> linarith

theorem tilde_succ (h t₀ σ : ℝ) (k t : ℕ) (hkt : k + 1 ≤ t) :
    betaTildeKT h t₀ σ k (t + 1) = betaTildeKT h t₀ σ k t * (1 - h / (t + t₀) * σ) := by
  unfold betaTildeKT
  rw [Finset.prod_Ico_succ_top hkt]

theorem tilde_self (h t₀ σ : ℝ) (k t : ℕ) (hkt : t ≤ k + 1) : betaTildeKT h t₀ σ k t = 1 := by
  unfold betaTildeKT
  rw [Finset.Ico_eq_empty_of_le hkt, Finset.prod_empty]

theorem beta_eq (h t₀ σ : ℝ) (k t : ℕ) :
    betaKT h t₀ σ k t = h / (k + t₀) * betaTildeKT h t₀ σ k t := rfl

theorem beta_succ (h t₀ σ : ℝ) (k t : ℕ) (hkt : k + 1 ≤ t) :
    betaKT h t₀ σ k (t + 1) = betaKT h t₀ σ k t * (1 - h / (t + t₀) * σ) := by
  rw [beta_eq, beta_eq, tilde_succ h t₀ σ k t hkt, mul_assoc]

theorem beta_self (h t₀ σ : ℝ) (t : ℕ) : betaKT h t₀ σ t (t + 1) = h / (t + t₀) := by
  rw [beta_eq, tilde_self h t₀ σ t (t + 1) le_rfl, mul_one]

theorem tilde_le (σ h t₀ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hh0 : 0 < h) (hht : h ≤ t₀)
    (k t : ℕ) : betaTildeKT h t₀ σ k t ≤ (((k : ℝ) + 1 + t₀) / (t + t₀)) ^ (σ * h) := by
  have ht0 : 0 < t₀ := lt_of_lt_of_le hh0 hht
  have hc : 0 ≤ σ * h := by positivity
  have base : ∀ t : ℕ, t ≤ k + 1 →
      betaTildeKT h t₀ σ k t ≤ (((k : ℝ) + 1 + t₀) / (t + t₀)) ^ (σ * h) := by
    intro t ht
    rw [tilde_self h t₀ σ k t ht]
    have ht' : (t : ℝ) ≤ k + 1 := by exact_mod_cast ht
    have htn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    refine Real.one_le_rpow ?_ hc
    rw [one_le_div (by linarith)]
    linarith
  rcases le_total t (k + 1) with ht | ht
  · exact base t ht
  · induction t, ht using Nat.le_induction with
    | base => exact base (k + 1) le_rfl
    | succ t ht ih =>
      rw [tilde_succ h t₀ σ k t ht]
      have htn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hx : 0 < (t : ℝ) + t₀ := by linarith
      have hf := (fac_bounds σ h t₀ hσ0 hσ1 hh0 hht t).1
      have hs := step_le (σ * h) ((t : ℝ) + t₀) hc hx
      have e : 1 - h / ((t : ℝ) + t₀) * σ = 1 - σ * h / ((t : ℝ) + t₀) := by ring
      rw [← e] at hs
      have hR0 : 0 ≤ ((k : ℝ) + 1 + t₀) / (t + t₀) := by positivity
      have hR1 : 0 ≤ ((t : ℝ) + t₀) / (t + t₀ + 1) := by positivity
      calc betaTildeKT h t₀ σ k t * (1 - h / (t + t₀) * σ)
          ≤ (((k : ℝ) + 1 + t₀) / (t + t₀)) ^ (σ * h) *
              (((t : ℝ) + t₀) / (t + t₀ + 1)) ^ (σ * h) :=
            mul_le_mul ih hs hf (Real.rpow_nonneg hR0 _)
        _ = (((k : ℝ) + 1 + t₀) / ((t + 1 : ℕ) + t₀)) ^ (σ * h) := by
            rw [← Real.mul_rpow hR0 hR1]
            congr 1
            push_cast
            field_simp
            ring

theorem rec2 (h σ x S f : ℝ) (hσ0 : 0 < σ) (hh : 2 / σ < h) (hx : 0 < x)
    (hf : f = 1 - h / x * σ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hS : S ≤ 2 * h / σ * (1 / x)) :
    f ^ 2 * S + (h / x) ^ 2 ≤ 2 * h / σ * (1 / (x + 1)) := by
  have hh0 : 0 < h := lt_trans (by positivity) hh
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * h / σ := ⟨_, rfl⟩
  rw [← hA] at hS ⊢
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAh : A ≤ h ^ 2 := by
    have h1 : 2 / σ * h ≤ h * h := mul_le_mul_of_nonneg_right hh.le hh0.le
    have e : 2 * h / σ = 2 / σ * h := by ring
    rw [hA, e]
    nlinarith
  have h1 : f ^ 2 * S ≤ f * (A * (1 / x)) :=
    calc f ^ 2 * S ≤ f ^ 2 * (A * (1 / x)) := mul_le_mul_of_nonneg_left hS (sq_nonneg f)
      _ ≤ f * (A * (1 / x)) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : f * (A * (1 / x)) = A / x - 2 * h ^ 2 / x ^ 2 := by
    rw [hf, hA]
    first | (field_simp; ring) | field_simp
  have e3 : A / x - A / (x + 1) = A / (x * (x + 1)) := by
    field_simp
    ring
  have h3 : A / (x * (x + 1)) ≤ h ^ 2 / x ^ 2 :=
    calc A / (x * (x + 1)) ≤ h ^ 2 / (x * (x + 1)) :=
          div_le_div_of_nonneg_right hAh (by positivity)
      _ ≤ h ^ 2 / x ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have e4 : A * (1 / (x + 1)) = A / (x + 1) := by ring
  have e5 : (h / x) ^ 2 = h ^ 2 / x ^ 2 := div_pow h x 2
  have e6 : 2 * h ^ 2 / x ^ 2 = 2 * (h ^ 2 / x ^ 2) := by ring
  rw [e4, e5]
  linarith

theorem rec3 (h σ x T f : ℝ) (hσ0 : 0 < σ) (hh : 2 / σ < h) (hx : 0 < x)
    (hf : f = 1 - h / x * σ) (hf0 : 0 ≤ f) (hT : T ≤ 4 / σ * (1 / x)) :
    f * T + h / x * (1 / x) ≤ 4 / σ * (1 / (x + 1)) := by
  have hh0 : 0 < h := lt_trans (by positivity) hh
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 / σ := ⟨_, rfl⟩
  rw [← hB] at hT ⊢
  have hB0 : 0 < B := by rw [hB]; positivity
  have hBh : B ≤ 3 * h := by
    have e : (4 : ℝ) / σ = 2 * (2 / σ) := by ring
    rw [hB, e]
    linarith
  have h1 : f * T ≤ f * (B * (1 / x)) := mul_le_mul_of_nonneg_left hT hf0
  have h2 : f * (B * (1 / x)) = B / x - 4 * (h / x ^ 2) := by
    rw [hf, hB]
    first | (field_simp; ring) | field_simp
  have e3 : B / x - B / (x + 1) = B / (x * (x + 1)) := by
    field_simp
    ring
  have h3 : B / (x * (x + 1)) ≤ 3 * h / x ^ 2 :=
    calc B / (x * (x + 1)) ≤ 3 * h / (x * (x + 1)) :=
          div_le_div_of_nonneg_right hBh (by positivity)
      _ ≤ 3 * h / x ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have e4 : B * (1 / (x + 1)) = B / (x + 1) := by ring
  have e5 : h / x * (1 / x) = h / x ^ 2 := by
    field_simp
  have e6 : 3 * h / x ^ 2 = 3 * (h / x ^ 2) := by ring
  rw [e4, e5]
  linarith

theorem sq_sum (σ h t₀ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hht : h ≤ t₀) (hh : 2 / σ < h)
    (t : ℕ) : ∑ k ∈ Finset.Ico 1 t, betaKT h t₀ σ k t ^ 2 ≤ 2 * h / σ * (1 / (t + t₀)) := by
  have hh0 : 0 < h := lt_trans (by positivity) hh
  have ht0 : 0 < t₀ := lt_of_lt_of_le hh0 hht
  induction t with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (by norm_num), Finset.sum_empty]
    positivity
  | succ t ih =>
    have htn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      rw [Finset.Ico_eq_empty_of_le (by norm_num), Finset.sum_empty]
      positivity
    · rw [Finset.sum_Ico_succ_top hpos, beta_self]
      have hc : ∑ k ∈ Finset.Ico 1 t, betaKT h t₀ σ k (t + 1) ^ 2 =
          (1 - h / (t + t₀) * σ) ^ 2 * ∑ k ∈ Finset.Ico 1 t, betaKT h t₀ σ k t ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [beta_succ h t₀ σ k t (by have := (Finset.mem_Ico.mp hk).2; omega)]
        ring
      rw [hc]
      have hfb := fac_bounds σ h t₀ hσ0 hσ1 hh0 hht t
      have hr := rec2 h σ ((t : ℝ) + t₀) _ _ hσ0 hh (by linarith) rfl hfb.1 hfb.2 ih
      have e : (((t + 1 : ℕ) : ℝ)) + t₀ = (t : ℝ) + t₀ + 1 := by push_cast; ring
      rw [e]
      exact hr

theorem lin_sum (σ h t₀ : ℝ) (τ : ℕ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hht : h ≤ t₀)
    (hh : 2 / σ < h) (t : ℕ) :
    ∑ k ∈ Finset.Ico τ t, betaKT h t₀ σ k t * (1 / (k + t₀)) ≤ 4 / σ * (1 / (t + t₀)) := by
  have hh0 : 0 < h := lt_trans (by positivity) hh
  have ht0 : 0 < t₀ := lt_of_lt_of_le hh0 hht
  induction t with
  | zero =>
    rw [Finset.Ico_eq_empty_of_le (Nat.zero_le _), Finset.sum_empty]
    positivity
  | succ t ih =>
    have htn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    by_cases hτ : τ ≤ t
    · rw [Finset.sum_Ico_succ_top hτ, beta_self]
      have hc : ∑ k ∈ Finset.Ico τ t, betaKT h t₀ σ k (t + 1) * (1 / (k + t₀)) =
          (1 - h / (t + t₀) * σ) * ∑ k ∈ Finset.Ico τ t, betaKT h t₀ σ k t * (1 / (k + t₀)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [beta_succ h t₀ σ k t (by have := (Finset.mem_Ico.mp hk).2; omega)]
        ring
      rw [hc]
      have hfb := fac_bounds σ h t₀ hσ0 hσ1 hh0 hht t
      have hr := rec3 h σ ((t : ℝ) + t₀) _ _ hσ0 hh (by linarith) rfl hfb.1 ih
      have e : (((t + 1 : ℕ) : ℝ)) + t₀ = (t : ℝ) + t₀ + 1 := by push_cast; ring
      rw [e]
      exact hr
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      positivity

end ScalableMARLAux

theorem solution (σ h t₀ : ℝ) (τ : ℕ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hτ : 1 ≤ τ)
    (hht : h ≤ t₀) (hh : 2 / σ < h) (h4 : 4 * σ * h ≤ t₀) (hτt : (τ : ℝ) ≤ t₀) :
    (∀ k t : ℕ,
      betaKT h t₀ σ k t ≤ h / (k + t₀) * ((k + 1 + t₀) / (t + t₀)) ^ (σ * h) ∧
      betaTildeKT h t₀ σ k t ≤ ((k + 1 + t₀) / (t + t₀)) ^ (σ * h)) ∧
    (∀ t : ℕ, ∑ k ∈ Finset.Ico 1 t, betaKT h t₀ σ k t ^ 2 ≤ 2 * h / σ * (1 / (t + t₀))) ∧
    (∀ t : ℕ, ∑ k ∈ Finset.Ico τ t,
        betaKT h t₀ σ k t * ∑ ℓ ∈ Finset.Ico (k + 1 - τ) k, h / (ℓ + t₀) ≤
      8 * h * τ / σ * (1 / (t + t₀))) := by
  have hh0 : 0 < h := lt_trans (by positivity) hh
  have ht0 : 0 < t₀ := lt_of_lt_of_le hh0 hht
  refine ⟨fun k t => ?_, ScalableMARLAux.sq_sum σ h t₀ hσ0 hσ1 hht hh, fun t => ?_⟩
  · have hT := ScalableMARLAux.tilde_le σ h t₀ hσ0 hσ1 hh0 hht k t
    have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨?_, hT⟩
    rw [ScalableMARLAux.beta_eq]
    exact mul_le_mul_of_nonneg_left hT (by positivity)
  · have htn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hL := ScalableMARLAux.lin_sum σ h t₀ τ hσ0 hσ1 hht hh t
    have hterm : ∀ k ∈ Finset.Ico τ t,
        betaKT h t₀ σ k t * ∑ ℓ ∈ Finset.Ico (k + 1 - τ) k, h / (ℓ + t₀) ≤
          2 * h * τ * (betaKT h t₀ σ k t * (1 / (k + t₀))) := by
      intro k hk
      have hτk : τ ≤ k := (Finset.mem_Ico.mp hk).1
      have hτk' : (τ : ℝ) ≤ k := by exact_mod_cast hτk
      have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hb0 : 0 ≤ betaKT h t₀ σ k t := by
        rw [ScalableMARLAux.beta_eq]
        refine mul_nonneg (by positivity) ?_
        unfold betaTildeKT
        exact Finset.prod_nonneg fun l _ =>
          (ScalableMARLAux.fac_bounds σ h t₀ hσ0 hσ1 hh0 hht l).1
      have hin : ∑ ℓ ∈ Finset.Ico (k + 1 - τ) k, h / ((ℓ : ℝ) + t₀) ≤
          (τ : ℝ) * (2 * h / (k + t₀)) := by
        have h1 : ∑ ℓ ∈ Finset.Ico (k + 1 - τ) k, h / ((ℓ : ℝ) + t₀) ≤
            (Finset.Ico (k + 1 - τ) k).card • (2 * h / ((k : ℝ) + t₀)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun l hl => ?_
          have hl1 : k + 1 ≤ l + τ := by have := (Finset.mem_Ico.mp hl).1; omega
          have hl1' : (k : ℝ) + 1 ≤ l + τ := by exact_mod_cast hl1
          have hln : (0 : ℝ) ≤ l := Nat.cast_nonneg l
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left
            (show (k : ℝ) + t₀ ≤ 2 * (l + t₀) by linarith) hh0.le]
        refine le_trans h1 ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Ico]
        exact_mod_cast (show k - (k + 1 - τ) ≤ τ by omega)
      calc betaKT h t₀ σ k t * ∑ ℓ ∈ Finset.Ico (k + 1 - τ) k, h / ((ℓ : ℝ) + t₀)
          ≤ betaKT h t₀ σ k t * ((τ : ℝ) * (2 * h / (k + t₀))) :=
            mul_le_mul_of_nonneg_left hin hb0
        _ = 2 * h * τ * (betaKT h t₀ σ k t * (1 / (k + t₀))) := by ring
    calc ∑ k ∈ Finset.Ico τ t,
          betaKT h t₀ σ k t * ∑ ℓ ∈ Finset.Ico (k + 1 - τ) k, h / ((ℓ : ℝ) + t₀)
        ≤ ∑ k ∈ Finset.Ico τ t, 2 * h * τ * (betaKT h t₀ σ k t * (1 / (k + t₀))) :=
          Finset.sum_le_sum hterm
      _ = 2 * h * τ * ∑ k ∈ Finset.Ico τ t, betaKT h t₀ σ k t * (1 / (k + t₀)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * h * τ * (4 / σ * (1 / (t + t₀))) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 8 * h * τ / σ * (1 / (t + t₀)) := by ring
