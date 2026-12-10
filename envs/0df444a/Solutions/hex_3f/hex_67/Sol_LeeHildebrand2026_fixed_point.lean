-- Prove2me | solution 1 for LeeHildebrand2026.fixed_point
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:17:09.483929+00:00
-- url     : https://prove2.me/submissions/94aa4b00-d69f-4d59-be09-b31d7ec7da3d

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution {m n : ℕ} (A B : Fin m → Fin n → ℝ) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n))
    (hP₁ : ¬ PricingFeasible A S₁) (hP₂ : ¬ PricingFeasible (fun j i => B i j) S₂) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    IsSampledNash A B S₁ S₂ x y ↔ IsNash A B x y := by
  have hA : ∀ x', payoff A x' y = ∑ i, x' i * rowPay A i y := by
    intro x'; unfold payoff rowPay
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hB : ∀ y', payoff B x y' = ∑ j, y' j * rowPay (fun j i => B i j) j x := by
    intro y'; unfold payoff rowPay
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hsingle : ∀ {k : ℕ} (i : Fin k), IsMixed (Pi.single i (1:ℝ) : Fin k → ℝ) := by
    intro k i; refine ⟨fun j => ?_, by simp⟩
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  have hev : ∀ {k : ℕ} (i : Fin k) (f : Fin k → ℝ), ∑ j, (Pi.single i (1:ℝ) : Fin k → ℝ) j * f j = f i := by
    intro k i f; simp [Pi.single_apply]
  have havg : ∀ {k : ℕ} (z : Fin k → ℝ) (f : Fin k → ℝ) (P : ℝ), IsMixed z → (∀ i, f i ≤ P) →
      ∑ i, z i * f i ≤ P := by
    intro k z f P hz hf
    calc ∑ i, z i * f i ≤ ∑ i, z i * P :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hz.1 i)
      _ = P := by rw [← Finset.sum_mul, hz.2, one_mul]
  have hsingS : ∀ {k : ℕ} (S : Finset (Fin k)) (i : Fin k), i ∈ S →
      SupportedOn (Pi.single i (1:ℝ) : Fin k → ℝ) S := by
    intro k S i hi l hl
    have : l ≠ i := fun e => hl (e ▸ hi)
    simp [Pi.single_apply, this]
  constructor
  · intro h
    obtain ⟨hx, hy, hsx, hsy, h1, h2⟩ := h
    have r1 : ∀ i, rowPay A i y ≤ payoff A x y := by
      intro i
      have hin : ∀ s ∈ S₁, rowPay A s y ≤ payoff A x y := fun s hs => by
        have := h1 _ (hsingle s) (hsingS S₁ s hs); rw [hA (Pi.single s 1), hev] at this; exact this
      by_cases hi : i ∈ S₁
      · exact hin i hi
      · by_contra hc
        push_neg at hc
        exact hP₁ ⟨i, hi, y, hy, fun s hs => (hin s hs).trans hc.le⟩
    have r2 : ∀ j, rowPay (fun j i => B i j) j x ≤ payoff B x y := by
      intro j
      have hin : ∀ s ∈ S₂, rowPay (fun j i => B i j) s x ≤ payoff B x y := fun s hs => by
        have := h2 _ (hsingle s) (hsingS S₂ s hs); rw [hB (Pi.single s 1), hev] at this; exact this
      by_cases hj : j ∈ S₂
      · exact hin j hj
      · by_contra hc
        push_neg at hc
        exact hP₂ ⟨j, hj, x, hx, fun s hs => (hin s hs).trans hc.le⟩
    refine ⟨hx, hy, fun x' hx' => ?_, fun y' hy' => ?_⟩
    · rw [hA x']; exact havg _ _ _ hx' r1
    · rw [hB y']; exact havg _ _ _ hy' r2
  · intro h
    obtain ⟨hx, hy, h1, h2⟩ := h
    have r1 : ∀ i, rowPay A i y ≤ payoff A x y := fun i => by
      have := h1 _ (hsingle i); rw [hA (Pi.single i 1), hev] at this; exact this
    have r2 : ∀ j, rowPay (fun j i => B i j) j x ≤ payoff B x y := fun j => by
      have := h2 _ (hsingle j); rw [hB (Pi.single j 1), hev] at this; exact this
    have hsx : SupportedOn x S₁ := by
      intro i hi
      obtain ⟨s, hs, hlt⟩ : ∃ s ∈ S₁, rowPay A i y < rowPay A s y := by
        by_contra hc
        push_neg at hc
        exact hP₁ ⟨i, hi, y, hy, hc⟩
      by_contra hne
      have hxi : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hne)
      have hlt2 : rowPay A i y < payoff A x y := lt_of_lt_of_le hlt (r1 s)
      have : payoff A x y < payoff A x y := by
        calc payoff A x y = ∑ l, x l * rowPay A l y := hA x
          _ < ∑ l, x l * payoff A x y :=
              Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (r1 l) (hx.1 l))
                ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt2 hxi⟩
          _ = payoff A x y := by rw [← Finset.sum_mul, hx.2, one_mul]
      exact lt_irrefl _ this
    have hsy : SupportedOn y S₂ := by
      intro j hj
      obtain ⟨s, hs, hlt⟩ : ∃ s ∈ S₂, rowPay (fun j i => B i j) j x < rowPay (fun j i => B i j) s x := by
        by_contra hc
        push_neg at hc
        exact hP₂ ⟨j, hj, x, hx, hc⟩
      by_contra hne
      have hyj : 0 < y j := lt_of_le_of_ne (hy.1 j) (Ne.symm hne)
      have hlt2 : rowPay (fun j i => B i j) j x < payoff B x y := lt_of_lt_of_le hlt (r2 s)
      have : payoff B x y < payoff B x y := by
        calc payoff B x y = ∑ l, y l * rowPay (fun j i => B i j) l x := hB y
          _ < ∑ l, y l * payoff B x y :=
              Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_left (r2 l) (hy.1 l))
                ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt2 hyj⟩
          _ = payoff B x y := by rw [← Finset.sum_mul, hy.2, one_mul]
      exact lt_irrefl _ this
    exact ⟨hx, hy, hsx, hsy, fun x' hm _ => h1 x' hm, fun y' hm _ => h2 y' hm⟩


