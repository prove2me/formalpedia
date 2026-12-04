-- Prove2me | solution 1 for ScalableMARL.lemma_12_weighted_sum
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:39:05.117548+00:00
-- url     : https://prove2.me/submissions/259ceca8-4ea4-4b9a-8bf1-c8191190a6f7

import Mathlib
import Definitions.hex_fc.hex_18.Def_ScalableMARL_StepSizes

open ScalableMARL

namespace ScalableMARLAux

theorem step (s h x d ω E : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hx1 : 1 ≤ x) (hh : 0 < h)
    (hhx : h / x ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hlo : 1 ≤ h * d * (1 - s))
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hE : E ≤ 1 / (s * x ^ ω)) :
    (1 - h / x * d) * E + h / x * d * (1 / x ^ ω) ≤ 1 / (s * (x + 1) ^ ω) := by
  have hx0 : 0 < x := by linarith
  have hX : 0 < x ^ ω := Real.rpow_pos_of_pos hx0 ω
  have hY : 0 < (x + 1) ^ ω := Real.rpow_pos_of_pos (by linarith) ω
  have ha0 : 0 ≤ h / x * d := by positivity
  have ha1 : h / x * d ≤ 1 / 2 := by
    calc h / x * d ≤ h / x * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ ≤ 1 / 2 := by rw [mul_one]; exact hhx
  have ha_lo : 1 / x ≤ h / x * d * (1 - s) := by
    rw [show h / x * d * (1 - s) = (h * d * (1 - s)) / x by ring]
    exact div_le_div_of_nonneg_right hlo hx0.le
  have hb : (x - 1) / x ≤ x / (x + 1) := by
    rw [div_le_div_iff₀ hx0 (by linarith)]; nlinarith
  have hr : x / (x + 1) ≤ (x / (x + 1)) ^ ω := by
    have h01 : x / (x + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hp : 0 < x / (x + 1) := by positivity
    calc x / (x + 1) = (x / (x + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hp h01 hω1
  have hXY : (x / (x + 1)) ^ ω = x ^ ω / (x + 1) ^ ω := Real.div_rpow hx0.le (by linarith) ω
  have key : 1 - h / x * d * (1 - s) ≤ x ^ ω / (x + 1) ^ ω := by
    have e : 1 - 1 / x = (x - 1) / x := by field_simp
    rw [← hXY]
    linarith
  have key2 : (1 - h / x * d * (1 - s)) * (x + 1) ^ ω ≤ x ^ ω := by
    have := mul_le_mul_of_nonneg_right key hY.le
    rwa [div_mul_cancel₀ _ hY.ne'] at this
  have h1 : (1 - h / x * d) * E ≤ (1 - h / x * d) * (1 / (s * x ^ ω)) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h2 : (1 - h / x * d) * (1 / (s * x ^ ω)) + h / x * d * (1 / x ^ ω) =
      (1 - h / x * d * (1 - s)) / (s * x ^ ω) := by
    field_simp
    ring
  have h3 : (1 - h / x * d * (1 - s)) / (s * x ^ ω) ≤ 1 / (s * (x + 1) ^ ω) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end ScalableMARLAux

theorem solution (σ γ h t₀ ω : ℝ) (dbar : ℕ → ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd : ∀ k, σ ≤ dbar k ∧ dbar k ≤ 1)
    (hσh : 1 ≤ σ * h * (1 - Real.sqrt γ)) (ht₀ : 1 ≤ t₀) (hα : h / t₀ ≤ 1 / 2)
    (hω0 : 0 < ω) (hω1 : ω ≤ 1) (τ t : ℕ) :
    ∑ k ∈ Finset.Ico τ t, bKT h t₀ dbar k t * (1 / ((k : ℝ) + t₀) ^ ω) ≤
      1 / (Real.sqrt γ * ((t : ℝ) + t₀) ^ ω) := by
  have hs0 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
  have hs1 : Real.sqrt γ < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hγ1
  have hh : 0 < h := by
    by_contra hc
    push_neg at hc
    have := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hσ0.le (sub_nonneg.mpr hs1.le)) hc
    linarith
  have hxn : ∀ n : ℕ, 1 ≤ (n : ℝ) + t₀ := fun n => by
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hpos : ∀ n : ℕ, 0 < 1 / (Real.sqrt γ * ((n : ℝ) + t₀) ^ ω) := fun n => by
    have := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hxn n)) ω
    positivity
  induction t with
  | zero => rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact (hpos 0).le
  | succ t ih =>
    by_cases hτ : τ ≤ t
    · rw [Finset.sum_Ico_succ_top hτ]
      have hrec : ∀ k ∈ Finset.Ico τ t,
          bKT h t₀ dbar k (t + 1) * (1 / ((k : ℝ) + t₀) ^ ω) =
            (1 - h / ((t : ℝ) + t₀) * dbar t) *
              (bKT h t₀ dbar k t * (1 / ((k : ℝ) + t₀) ^ ω)) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        unfold bKT
        rw [Finset.prod_Ico_succ_top (by omega)]
        ring
      rw [Finset.sum_congr rfl hrec, ← Finset.mul_sum]
      have hlast : bKT h t₀ dbar t (t + 1) = h / ((t : ℝ) + t₀) * dbar t := by
        unfold bKT
        rw [Finset.Ico_self, Finset.prod_empty, mul_one]
      rw [hlast]
      have hlo : 1 ≤ h * dbar t * (1 - Real.sqrt γ) := by
        have h1 : σ * h * (1 - Real.sqrt γ) ≤ h * dbar t * (1 - Real.sqrt γ) := by
          have := mul_le_mul_of_nonneg_right ((hd t).1)
            (mul_nonneg hh.le (sub_nonneg.mpr hs1.le))
          linarith
        linarith
      have hhx : h / ((t : ℝ) + t₀) ≤ 1 / 2 :=
        le_trans (div_le_div_of_nonneg_left hh.le (by linarith) (by
          have := Nat.cast_nonneg (α := ℝ) t; linarith)) hα
      have := ScalableMARLAux.step (Real.sqrt γ) h ((t : ℝ) + t₀) (dbar t) ω _ hs0 hs1 (hxn t) hh
        hhx (le_trans hσ0.le (hd t).1) (hd t).2 hlo hω0 hω1 ih
      have e : ((t + 1 : ℕ) : ℝ) + t₀ = (t : ℝ) + t₀ + 1 := by push_cast; ring
      rw [e]
      exact this
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; exact (hpos _).le
