-- Prove2me | solution 1 for MCTSBandit.NonstatUCB.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:33:47.67957+00:00
-- url     : https://prove2.me/submissions/bf00bc68-7ac6-4623-b511-26c564c1d5a8

import Definitions.hex_a8.hex_cd.Def_MCTSBandit_NonstatUCB_UCB

open MeasureTheory

open MCTSBandit.NonstatUCB

universe u

theorem solution {Ω : Type u} [MeasurableSpace Ω] {K : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin K → ℕ → Ω → ℝ) (μ : Fin K → ℝ) (istar i : Fin K)
    (R β ξ η α : ℝ)
    (hR : 0 < R) (hβ : 1 < β) (hξ : 0 < ξ)
    (hη0 : (1 / 2 : ℝ) ≤ η) (hη1 : η < 1)
    (hα0 : ξ * η * (1 - η) ≤ α) (hα1 : α < ξ * (1 - η))
    (hα2 : 2 < α)
    (hM : IsNonstatMAB P X μ R β ξ η)
    (hopt : IsUniqueOpt μ istar) (hi : i ≠ istar) :
    ∀ (s t : ℕ), 1 ≤ t →
      Aidx (μ istar - μ i) β ξ α η t ≤ s → s ≤ t →
      P {ω | μ istar < ucb X β ξ α η i s t ω}
        ≤ ENNReal.ofReal ((t : ℝ) ^ (-α)) := by
  intro s t ht hs hst
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = μ istar - μ i := ⟨_, rfl⟩
  have hΔ : 0 < Δ := by rw [hΔdef]; exact sub_pos.mpr (hopt i hi)
  have hβ0 : 0 < β := by linarith
  have hη : 0 < 1 - η := by linarith
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hα : 0 < α := by linarith
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = β ^ (1 / ξ) * (t : ℝ) ^ (α / ξ) := ⟨_, rfl⟩
  have hz1 : 1 ≤ z := by
    rw [hzdef]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hβ.le (by positivity))
      (Real.one_le_rpow htR (by positivity))
  have hz0 : 0 < z := by linarith
  have hx0 : 0 < 2 / Δ * z := by positivity
  have hsR : (2 / Δ * z) ^ (1 / (1 - η)) ≤ (s : ℝ) := by
    have h1 : Aidx Δ β ξ α η t ≤ s := by rw [hΔdef]; exact hs
    unfold Aidx at h1
    have h2 : ((Aidx Δ β ξ α η t : ℕ) : ℝ) ≤ s := by
      unfold Aidx
      exact_mod_cast h1
    refine le_trans ?_ h2
    unfold Aidx
    rw [hzdef, ← mul_assoc]
    exact Nat.le_ceil _
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hsR
  have hs1 : 1 ≤ s := by
    have : 0 < s := by exact_mod_cast hs0
    omega
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = (s : ℝ) ^ (1 - η) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hSdef]; exact Real.rpow_pos_of_pos hs0 _
  have hpow : 2 / Δ * z ≤ S := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hsR hη.le
    rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hη.ne', Real.rpow_one] at h1
    rw [hSdef]
    exact h1
  have hbonus : bonus β ξ α η t s = z / S := by
    unfold bonus
    rw [hzdef, hSdef]
  have hzS : z / S ≤ Δ / 2 := by
    rw [div_le_iff₀ hS0]
    have h1 := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ Δ / 2 by positivity)
    have e : Δ / 2 * (2 / Δ * z) = z := by field_simp
    linarith
  have hsplit : (s : ℝ) ^ η * S = s := by
    rw [hSdef, ← Real.rpow_add hs0]
    have : η + (1 - η) = 1 := by ring
    rw [this, Real.rpow_one]
  have hsub : {ω | μ istar < ucb X β ξ α η i s t ω} ⊆
      {ω | (s : ℝ) ^ η * z ≤ (s : ℝ) * empMean X i s ω - (s : ℝ) * μ i} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    unfold ucb at hω
    rw [hbonus] at hω
    have h2 : z / S ≤ empMean X i s ω - μ i := by linarith
    calc (s : ℝ) ^ η * z = (s : ℝ) ^ η * S * (z / S) := by field_simp
      _ = (s : ℝ) * (z / S) := by rw [hsplit]
      _ ≤ (s : ℝ) * (empMean X i s ω - μ i) := mul_le_mul_of_nonneg_left h2 hs0.le
      _ = (s : ℝ) * empMean X i s ω - (s : ℝ) * μ i := by ring
  have hzξ : z ^ ξ = β * (t : ℝ) ^ α := by
    rw [hzdef, Real.mul_rpow (Real.rpow_nonneg hβ0.le _) (Real.rpow_nonneg ht0.le _),
      ← Real.rpow_mul hβ0.le, ← Real.rpow_mul ht0.le, one_div_mul_cancel hξ.ne',
      div_mul_cancel₀ _ hξ.ne', Real.rpow_one]
  have hfin : β / z ^ ξ = (t : ℝ) ^ (-α) := by
    rw [hzξ, Real.rpow_neg ht0.le]
    have : 0 < (t : ℝ) ^ α := Real.rpow_pos_of_pos ht0 _
    field_simp
  calc P {ω | μ istar < ucb X β ξ α η i s t ω}
      ≤ P {ω | (s : ℝ) ^ η * z ≤ (s : ℝ) * empMean X i s ω - (s : ℝ) * μ i} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (β / z ^ ξ) := hM.upper i s hs1 z hz1
    _ = ENNReal.ofReal ((t : ℝ) ^ (-α)) := by rw [hfin]
