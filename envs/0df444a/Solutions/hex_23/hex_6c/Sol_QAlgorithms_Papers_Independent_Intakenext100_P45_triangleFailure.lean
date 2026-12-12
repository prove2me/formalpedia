-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P45.triangleFailure
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:10:57.375087+00:00
-- url     : https://prove2.me/submissions/33e3085a-a084-443a-9669-587eb5d14d84

import Definitions.hex_85.hex_8e.Def_QAlgorithms_Papers_Independent_Intakenext100_P45

open QAlgorithms.Papers.Independent.Intakenext100.P45
  (classicalOverlap classicalCoefficient classicalDistance)
open QAlgorithms.Papers.Independent.Dependency50.P28 (logNonnegativeExtended)

private lemma overlap_bddBelow (p q : Fin 2 → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    BddBelow (classicalOverlap p q '' Set.Icc 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (hp i) _) (Real.rpow_nonneg (hq i) _)

-- A lower bound at a single shared coordinate is uniform in the exponent.
private lemma le_classicalCoefficient_of_coordinate (p q : Fin 2 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i : Fin 2) {c : ℝ}
    (hc : 0 < c) (hcp : c ≤ p i) (hcq : c ≤ q i) : c ≤ classicalCoefficient p q := by
  unfold classicalCoefficient
  refine le_csInf ⟨classicalOverlap p q 0, ⟨0, by simp, rfl⟩⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  calc
    c = c ^ (1 - s) * c ^ s := by
      rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
    _ ≤ (p i) ^ (1 - s) * (q i) ^ s :=
      mul_le_mul (Real.rpow_le_rpow hc.le hcp (sub_nonneg.mpr hs.2))
        (Real.rpow_le_rpow hc.le hcq hs.1) (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hp i) _)
    _ ≤ classicalOverlap p q s := by
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (Real.rpow_nonneg (hp j) _) (Real.rpow_nonneg (hq j) _))
        (Finset.mem_univ i)

private lemma classicalDistance_eq_coe (p q : Fin 2 → ℝ) (h : 0 < classicalCoefficient p q) :
    classicalDistance p q = ((-Real.log (classicalCoefficient p q) : ℝ) : EReal) := by
  rw [classicalDistance, logNonnegativeExtended, if_pos h, EReal.coe_neg]

theorem solution : ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/2 ∧
    ∀ eps : ℝ, 0 < eps → eps < delta →
    let p : Fin 2 → ℝ := ![eps,1-eps]
    let q : Fin 2 → ℝ := ![1-eps,eps]
    let u : Fin 2 → ℝ := ![1/2,1/2]
    classicalDistance p q ≠ ⊤ ∧ classicalDistance p u ≠ ⊤ ∧
    classicalDistance u q ≠ ⊤ ∧
    Real.sqrt (classicalDistance p u).toReal + Real.sqrt (classicalDistance u q).toReal <
      Real.sqrt (classicalDistance p q).toReal := by
  refine ⟨1/1024, by norm_num, by norm_num, ?_⟩
  intro eps heps hsmall p q u
  have hhalf : eps < 1 / 2 := hsmall.trans (by norm_num)
  have hcomplement : 0 < 1 - eps := by linarith
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    fin_cases i
    · exact heps.le
    · exact hcomplement.le
  have hq : ∀ i, 0 ≤ q i := by
    intro i
    fin_cases i
    · exact hcomplement.le
    · exact heps.le
  have hu : ∀ i, 0 ≤ u i := by
    intro i
    fin_cases i <;> norm_num [u]
  have hpq : eps ≤ classicalCoefficient p q :=
    le_classicalCoefficient_of_coordinate p q hp hq 0 heps (by change eps ≤ eps; rfl)
      (by change eps ≤ 1 - eps; linarith)
  have hpu : 1 / 2 ≤ classicalCoefficient p u :=
    le_classicalCoefficient_of_coordinate p u hp hu 1 (by norm_num)
      (by change 1 / 2 ≤ 1 - eps; linarith) (by change (1 / 2 : ℝ) ≤ 1 / 2; rfl)
  have huq : 1 / 2 ≤ classicalCoefficient u q :=
    le_classicalCoefficient_of_coordinate u q hu hq 0 (by norm_num)
      (by change (1 / 2 : ℝ) ≤ 1 / 2; rfl) (by change 1 / 2 ≤ 1 - eps; linarith)
  have hpq_pos := heps.trans_le hpq
  have hpu_pos := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le hpu
  have huq_pos := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le huq
  rw [classicalDistance_eq_coe p q hpq_pos, classicalDistance_eq_coe p u hpu_pos,
    classicalDistance_eq_coe u q huq_pos]
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_top _, EReal.coe_ne_top _, ?_⟩
  simp only [EReal.toReal_coe]
  -- The two outer Bernoulli laws have a small overlap at the midpoint exponent.
  have hmid : classicalCoefficient p q ≤ classicalOverlap p q (1 / 2) :=
    csInf_le (overlap_bddBelow p q hp hq) ⟨1 / 2, by norm_num [Set.mem_Icc], rfl⟩
  have hoverlap : classicalOverlap p q (1 / 2) = 2 * Real.sqrt (eps * (1 - eps)) := by
    simp only [classicalOverlap, Fin.sum_univ_two, p, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul heps.le]
    ring
  have hproduct : eps * (1 - eps) < 1 / 1024 := by
    nlinarith only [hsmall, sq_nonneg eps]
  have hsqrt : Real.sqrt (eps * (1 - eps)) < 1 / 32 :=
    (Real.sqrt_lt' (by norm_num)).2 (by
      rw [show (1 / 32 : ℝ) ^ 2 = 1 / 1024 by norm_num]
      exact hproduct)
  have hsmallCoeff : classicalCoefficient p q < 1 / 16 := by
    rw [hoverlap] at hmid
    linarith
  have hlogpu := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hpu
  have hloguq := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) huq
  have hlogpq := Real.log_lt_log hpq_pos hsmallCoeff
  have hlogpow : Real.log (1 / 16) = 4 * Real.log (1 / 2) := by
    rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [hlogpow] at hlogpq
  have hlog_nonpos := Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  calc
    _ ≤ Real.sqrt (-Real.log (1 / 2)) + Real.sqrt (-Real.log (1 / 2)) :=
      add_le_add (Real.sqrt_le_sqrt (neg_le_neg hlogpu)) (Real.sqrt_le_sqrt (neg_le_neg hloguq))
    _ = Real.sqrt (4 * (-Real.log (1 / 2))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
      ring
    _ < _ := Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (neg_nonneg.mpr hlog_nonpos)) (by linarith)
