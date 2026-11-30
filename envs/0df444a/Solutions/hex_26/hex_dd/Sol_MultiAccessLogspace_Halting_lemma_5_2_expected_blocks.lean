-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_2_expected_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:06:46.921223+00:00
-- url     : https://prove2.me/submissions/584e8daf-de6d-44a0-b5b0-8250db0a6d1c

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Bool) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (q : ℝ≥0∞) (hq : ∀ i, P {ω | X i ω = true} = q)
    (N : Ω → ℕ∞) (hN : ∀ ω (n : ℕ), (n : ℕ∞) < N ω ↔ ∀ i < n, X i ω = false) :
    ∫⁻ ω, (N ω : ℝ≥0∞) ∂P = q⁻¹ := by
  classical
  -- tail-sum representation of an extended natural number
  have hrep : ∀ e : ℕ∞, (e : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < e then (1 : ℝ≥0∞) else 0 := by
    intro e
    induction e using ENat.recTopCoe with
    | top =>
      simp only [ENat.natCast_lt_top, if_true, ENat.toENNReal_top]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    | coe k =>
      rw [tsum_eq_sum (s := Finset.range k)]
      · simp only [Nat.cast_lt, ENat.toENNReal_coe]
        rw [Finset.sum_ite]
        have : (Finset.range k).filter (fun n => n < k) = Finset.range k := by
          ext n; simp
        simp [this]
      · intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        simp only [Nat.cast_lt]; rw [if_neg (by omega)]
  have hmeasS : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < N ω} := by
    intro n
    have : {ω | (n : ℕ∞) < N ω} = ⋂ i ∈ Finset.range n, X i ⁻¹' {false} := by
      ext ω; simp [hN]
    rw [this]
    exact Finset.measurableSet_biInter _ (fun i _ => hX i (measurableSet_singleton _))
  have hprob : ∀ n : ℕ, P {ω | (n : ℕ∞) < N ω} = (1 - q) ^ n := by
    intro n
    have : {ω | (n : ℕ∞) < N ω} = ⋂ i ∈ Finset.range n, X i ⁻¹' {false} := by
      ext ω; simp [hN]
    rw [this, hind.measure_inter_preimage_eq_mul (Finset.range n)
      (fun i _ => measurableSet_singleton _)]
    have h1 : ∀ i, P (X i ⁻¹' {false}) = 1 - q := by
      intro i
      have hc : X i ⁻¹' {false} = {ω | X i ω = true}ᶜ := by ext ω; simp
      rw [hc, prob_compl_eq_one_sub (s := {ω | X i ω = true}) (hX i (measurableSet_singleton true)), hq]
    simp [h1]
  have hq1 : q ≤ 1 := by rw [← hq 0]; exact prob_le_one
  calc ∫⁻ ω, (N ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, ∑' n : ℕ, Set.indicator {ω | (n : ℕ∞) < N ω} 1 ω ∂P := by
        congr 1; funext ω; rw [hrep (N ω)]; congr 1; funext n
        simp [Set.indicator]
    _ = ∑' n : ℕ, ∫⁻ ω, Set.indicator {ω | (n : ℕ∞) < N ω} 1 ω ∂P := by
        rw [lintegral_tsum]
        intro n; exact (measurable_one.indicator (hmeasS n)).aemeasurable
    _ = ∑' n : ℕ, (1 - q) ^ n := by
        congr 1; funext n
        rw [lintegral_indicator_one (hmeasS n), hprob n]
    _ = q⁻¹ := by
        rw [ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top hq1]
