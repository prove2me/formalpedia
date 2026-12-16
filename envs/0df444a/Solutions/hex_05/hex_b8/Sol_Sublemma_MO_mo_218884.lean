-- Prove2me | solution 1 for Sublemma.MO.mo_218884
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:34.109135+00:00
-- url     : https://prove2.me/submissions/c0d9e0a2-a34b-41af-8f3c-0b2df3b2f335

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory

theorem solution : ∀ (n : ℕ) (r : ℝ) (a b : Fin n → ℝ),
    0 ≤ r → (∀ i, a i ≤ b i) →
    (∀ x y : ℝ, x^2+y^2 ≤ r^2 → ∃ i, a i ≤ x ∧ x ≤ b i) →
    2*r ≤ ∑ i, (b i - a i) := by
  intro n r a b _ hab hcover
  have hsubset : Set.Icc (-r) r ⊆ ⋃ i : Fin n, Set.Icc (a i) (b i) := by
    intro x hx
    have h₁ : 0 ≤ x+r := by linarith [hx.1]
    have h₂ : 0 ≤ r-x := by linarith [hx.2]
    obtain ⟨i,hi⟩ := hcover x 0 (by nlinarith [mul_nonneg h₁ h₂])
    exact Set.mem_iUnion.2 ⟨i,hi⟩
  have hmeasure := (measure_mono (μ := volume) hsubset).trans
    (measure_iUnion_le (μ := volume) (fun i : Fin n => Set.Icc (a i) (b i)))
  simp only [Real.volume_Icc, tsum_fintype] at hmeasure
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))] at hmeasure
  have hsum : 0 ≤ ∑ i, (b i - a i) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hab i)
  have ht := (ENNReal.ofReal_le_ofReal_iff hsum).mp hmeasure
  linarith
