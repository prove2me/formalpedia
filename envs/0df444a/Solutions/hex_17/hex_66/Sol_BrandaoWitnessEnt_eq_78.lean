-- Prove2me | solution 1 for BrandaoWitnessEnt.eq_78
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:07:02.011334+00:00
-- url     : https://prove2.me/submissions/c755ec10-8c9c-42ca-a38c-09d1fa1a1b40

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

theorem w14_BrandaoWitnessEnt_eq_78_aux (q m : ℝ) (hq : 0 ≤ q) (hqm : q ≤ m) :
    q * (-Real.log m) ≤ Real.negMulLog q := by
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  · rw [Real.negMulLog, neg_mul, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hq' hqm) hq

theorem solution (d : ℕ) (hd : 2 ≤ d) (c : Fin d → ℝ) (hanti : Antitone c) (hc : ∀ i, 0 ≤ c i)
    (hsum : ∑ i, c i ^ 2 = 1) :
    Real.binEntropy ((1 + Real.sqrt (1 - 4 * c ⟨0, by omega⟩ ^ 2 * c ⟨1, by omega⟩ ^ 2)) / 2) ≤
      ∑ i, Real.negMulLog (c i ^ 2) := by
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have hp0 : ∀ i, 0 ≤ c i ^ 2 := fun i => sq_nonneg _
  have hmax : ∀ i, c i ^ 2 ≤ c i0 ^ 2 := fun i =>
    pow_le_pow_left₀ (hc i) (hanti (Fin.mk_le_mk.mpr (Nat.zero_le _))) 2
  have h2 : ∀ i, i ≠ i0 → c i0 ^ 2 + c i ^ 2 ≤ 1 := by
    intro i hi
    have := Finset.sum_le_univ_sum_of_nonneg (s := {i0, i}) (f := fun j => c j ^ 2) hp0
    rwa [Finset.sum_pair (Ne.symm hi), hsum] at this
  have h01 : i1 ≠ i0 := by simp [hi0, hi1, Fin.ext_iff]
  have hab := h2 i1 h01
  set a := c i0 ^ 2 with ha
  set b := c i1 ^ 2 with hb
  have hb0 : 0 ≤ b := hp0 i1
  have ha0 : 0 < a := by
    by_contra h
    have : ∑ i, c i ^ 2 ≤ ∑ i : Fin d, (0 : ℝ) :=
      Finset.sum_le_sum fun i _ => (hmax i).trans (not_lt.mp h)
    simp only [Finset.sum_const_zero] at this
    linarith
  rcases le_total a (1 / 2) with hhalf | hhalf
  · calc Real.binEntropy _ ≤ Real.log 2 := Real.binEntropy_le_log_two
      _ ≤ -Real.log a := by
        have : Real.log a ≤ Real.log (1 / 2) := Real.log_le_log ha0 hhalf
        rw [one_div, Real.log_inv] at this
        linarith
      _ = ∑ i, c i ^ 2 * (-Real.log a) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        w14_BrandaoWitnessEnt_eq_78_aux _ _ (hp0 i) (hmax i)
  · have ha1 : a ≤ 1 := by linarith
    have hsq : 2 * a - 1 ≤ Real.sqrt (1 - 4 * a * b) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hsq1 : Real.sqrt (1 - 4 * a * b) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith
    have hrest : ∑ i ∈ Finset.univ.erase i0, c i ^ 2 = 1 - a := by
      rw [← hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      ring
    calc Real.binEntropy _ ≤ Real.binEntropy a :=
          Real.binEntropy_strictAntiOn.antitoneOn ⟨by linarith, ha1⟩
            ⟨by linarith, by linarith⟩ (by linarith)
      _ = Real.negMulLog a + (1 - a) * (-Real.log (1 - a)) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
        ring
      _ = Real.negMulLog a + ∑ i ∈ Finset.univ.erase i0, c i ^ 2 * (-Real.log (1 - a)) := by
        rw [← Finset.sum_mul, hrest]
      _ ≤ Real.negMulLog a + ∑ i ∈ Finset.univ.erase i0, Real.negMulLog (c i ^ 2) := by
        gcongr with i hi
        refine w14_BrandaoWitnessEnt_eq_78_aux _ _ (hp0 i) ?_
        have := h2 i (Finset.ne_of_mem_erase hi)
        linarith
      _ = _ := Finset.add_sum_erase Finset.univ (fun i => Real.negMulLog (c i ^ 2))
        (Finset.mem_univ i0)
