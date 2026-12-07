-- Prove2me | solution 1 for ShortPathDequant.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:24:55.243191+00:00
-- url     : https://prove2.me/submissions/724f6ed1-df4d-4f90-8dbc-020237cf1a5c

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant in
theorem solution {n k : ℕ} (I : WCSP n k) : (n : ℝ) / 2 ≤ I.light.card := by
  have hdeg : ∀ i, 0 ≤ I.deg i := fun i =>
    Finset.sum_nonneg fun j _ => by exact_mod_cast (I.w_pos j).le
  set Hv := (univ : Finset (Fin n)).filter fun i => ¬ (I.deg i ≤ 2 * I.davg) with hHv
  have hcard : (I.light.card : ℝ) + Hv.card = n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => I.deg i ≤ 2 * I.davg)
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold WCSP.light
    exact_mod_cast this
  have hsumH : (Hv.card : ℝ) * (2 * I.davg) ≤ I.Sigma := by
    calc (Hv.card : ℝ) * (2 * I.davg) = ∑ i ∈ Hv, 2 * I.davg := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Hv, I.deg i := Finset.sum_le_sum fun i hi => by
          have := (Finset.mem_filter.1 hi).2; push_neg at this; exact this.le
      _ ≤ ∑ i, I.deg i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => hdeg i)
      _ = I.Sigma := rfl
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hSig : 0 ≤ I.Sigma := Finset.sum_nonneg fun i _ => hdeg i
  rcases lt_or_eq_of_le hSig with hpos | hzero
  · have hdav : I.davg = I.Sigma / n := rfl
    rw [hdav] at hsumH
    have : (Hv.card : ℝ) * 2 ≤ n := by
      have h2 : (Hv.card : ℝ) * (2 * (I.Sigma / n)) * n = (Hv.card : ℝ) * 2 * I.Sigma := by
        field_simp
      have := mul_le_mul_of_nonneg_right hsumH hnR.le
      rw [h2] at this
      nlinarith
    linarith
  · have hempty : Hv = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have h := (Finset.mem_filter.1 hi).2
      have hdav : I.davg = 0 := by unfold WCSP.davg; rw [← hzero]; simp
      rw [hdav] at h
      have : I.deg i ≤ I.Sigma := Finset.single_le_sum (fun j _ => hdeg j) (Finset.mem_univ i)
      rw [← hzero] at this; exact h (by linarith)
    rw [hempty] at hcard; simp at hcard
    rw [hcard]; linarith
