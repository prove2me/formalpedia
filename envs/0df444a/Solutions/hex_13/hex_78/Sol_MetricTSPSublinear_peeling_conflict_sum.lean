-- Prove2me | solution 1 for MetricTSPSublinear.peeling_conflict_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:26:25.357193+00:00
-- url     : https://prove2.me/submissions/00b7f08e-fc0e-4a45-864f-0a4b22430ab2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem solution {Seg Rep : Type} [Fintype Seg] [Fintype Rep] [DecidableEq Seg]
    [DecidableEq Rep] (PC : Seg → Finset Rep) (X : Finset Rep) (S : Finset Seg) (Δ : ℕ)
    (hdeg : ∀ r, r ∉ X → (S.filter (fun e => r ∈ PC e)).card ≤ Δ)
    (Ustar ε : ℝ) (hU : 0 < Ustar) (hε : 0 < ε) :
    ∑ e ∈ S, (PC e \ X).card ≤ Δ * Fintype.card Rep ∧
    ((S.filter (fun e => (Δ * Fintype.card Rep : ℝ) / (ε * Ustar) < ((PC e \ X).card : ℝ))).card : ℝ)
      ≤ ε * Ustar := by
  have hsum : ∑ e ∈ S, (PC e \ X).card ≤ Δ * Fintype.card Rep := by
    have h1 : ∀ e ∈ S, (PC e \ X).card = ∑ r ∈ Finset.univ \ X, if r ∈ PC e then 1 else 0 := by
      intro e _
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      congr 1; ext r; simp [and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    calc ∑ r ∈ Finset.univ \ X, ∑ e ∈ S, (if r ∈ PC e then 1 else 0)
        = ∑ r ∈ Finset.univ \ X, (S.filter (fun e => r ∈ PC e)).card := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      _ ≤ ∑ r ∈ Finset.univ \ X, Δ := Finset.sum_le_sum (fun r hr => hdeg r (by simpa using hr))
      _ = (Finset.univ \ X).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card Rep * Δ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
      _ = Δ * Fintype.card Rep := Nat.mul_comm _ _
  refine ⟨hsum, ?_⟩
  set B : ℝ := (Δ * Fintype.card Rep : ℝ)
  set F := S.filter (fun e => B / (ε * Ustar) < ((PC e \ X).card : ℝ))
  have hεU : 0 < ε * Ustar := mul_pos hε hU
  have hB : (∑ e ∈ S, ((PC e \ X).card : ℝ)) ≤ B := by
    have h2 : ((∑ e ∈ S, (PC e \ X).card : ℕ) : ℝ) ≤ ((Δ * Fintype.card Rep : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsum
    simp only [B]; rw [Nat.cast_sum, Nat.cast_mul] at h2; exact h2
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF]; simp; exact hεU.le
  have hlt : (F.card : ℝ) * (B / (ε * Ustar)) < ∑ e ∈ F, ((PC e \ X).card : ℝ) := by
    have := Finset.sum_lt_sum_of_nonempty hF (f := fun _ => B / (ε * Ustar))
      (g := fun e => ((PC e \ X).card : ℝ)) (fun e he => (Finset.mem_filter.mp he).2)
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hle : ∑ e ∈ F, ((PC e \ X).card : ℝ) ≤ ∑ e ∈ S, ((PC e \ X).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hmain : (F.card : ℝ) * (B / (ε * Ustar)) < B := lt_of_lt_of_le hlt (hle.trans hB)
  have hBpos : 0 < B := by
    by_contra h; push Not at h
    have hB0 : 0 ≤ B := by simp only [B]; positivity
    have : B = 0 := le_antisymm h hB0
    rw [this] at hmain; simp at hmain
  rw [mul_div_assoc'] at hmain
  rw [div_lt_iff₀ hεU] at hmain
  have : (F.card : ℝ) * B < B * (ε * Ustar) := by linarith
  nlinarith
