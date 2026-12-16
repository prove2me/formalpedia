-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_4_3_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:30:18.524891+00:00
-- url     : https://prove2.me/submissions/78006c0b-0d9f-442e-b5c7-2dc928219c05

import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_c8.hex_59.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Continuity
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_4_3_5`

Title: Cleared second Bailey specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.5, p. 90.
Follows from: only in part, from `RNotes.PartII.Chapter04.Entry_4_3_5.entry435_cleared_identity`. rnote proves, for ‖q‖<1 and all complex a, b, the cleared identity clearedLeftSeries = clearedRightSeries. clearedLeftTerm n = (-1)^n H435 q^(n(n+1)) (aq;q)_inf (-a q^(2n+2);q)_inf/(q^2;q^2)_n, which is (aq;q)_inf times the node's left summand (H435 a b q n = prod_{k<n}(b - a^2 q^(2+2k)) = ch04ScaledPoch b (a^2 q^2) (q^2) n), and clearedRightTerm n is exactly the
node's right summand ((aq;q)_n H435 (1 - a q^(2n+1)) a^n q^(n(5n+3)/2) (b q^(2n+2);q^2)_inf/(q;q)_n). So the node's identity (aq;q)_inf * sum(left) = sum(right) follows from tsum_mul_left on the left side without any division. Missing: summability of the left and right series (not exported).
Difference: Node asks for Summable/HasSum while rnote states equality of tsums; summability of the series is not exported as a standalone theorem for this entry (the majorant bounds are used inside the continuity proofs only), so it would have to be re-proved.
Difference: rnote has the factor (aq;q)_inf inside each cleared left term; the node keeps it as an outside prefactor (equal via tsum_mul_left, no summability needed).
Difference: rnote also proves a literal ordinary-quotient version `entry435_literal_identity` on a restricted locus (b <> 0, denominators nonzero); not the node.
-/
namespace RamanujanLostNotebook.PartII

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih => rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma qPochInf_eq : ∀ (x y : ℂ),
    qPochInf x y = RNotes.qPochhammerInfinity x y := by
  intro x y
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

private lemma ch04ScaledPoch_eq_H435 (a b q : ℂ) (n : ℕ) :
    ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n =
      RNotes.PartII.Chapter04.Entry_4_3_5.H435 a b q n := by
  simp only [ch04ScaledPoch, RNotes.PartII.Chapter04.Entry_4_3_5.H435,
    RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch]
  apply Finset.prod_congr rfl
  intro k hk
  ring

private lemma ch04ScaledPoch_eq_scaledFinitePoch (a b q : ℂ) (n : ℕ) :
    ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n =
      RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch b (-(a ^ 2 * q ^ 2)) (q ^ 2) n := by
  rw [ch04ScaledPoch_eq_H435]
  rfl

private lemma summable_nodeLeft (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
        q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q /
          qPoch (q ^ 2) (q ^ 2) n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  let R : ℝ := ‖a‖ + 1
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    RNotes.PartII.Chapter04.Entry_4_2_16.exists_denominatorTail_norm_bound q hq R hR0
  have hEuler : RNotes.qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hCq 0)
  let K : ℝ := ‖b‖ + ‖a ^ 2 * q ^ 2‖
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  let D : ℝ := Ct * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ => D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hH : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ ≤ K ^ n := by
    rw [ch04ScaledPoch_eq_scaledFinitePoch]
    have h := RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
      b (-(a ^ 2 * q ^ 2)) (q ^ 2) hq2 n
    have hbase : ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖ = K := by
      dsimp [K]
      simp only [norm_neg]
    rwa [hbase] at h
  have hneg : ‖qPochInf (-a * q ^ (2 * n + 2)) q‖ ≤ Ct := by
    rw [qPochInf_eq]
    change ‖RNotes.qPochhammerInfinity (-a * q ^ (2 * n + 2)) q‖ ≤ Ct
    have h := hCt a (by dsimp [R]; linarith) (2 * n + 1)
    rwa [← RNotes.PartII.Chapter04.Entry_4_3_5.aNegativeTail_eq_denominatorTail] at h
  have hweight : ‖q‖ ^ (n * (n + 1)) ≤ ‖q‖ ^ (n ^ 2) := by
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hQinv : ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤ Cq := by
    rw [qPoch_eq_finite]
    simpa [norm_inv] using hCq n
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hA : 0 ≤ ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ := norm_nonneg _
  have hB : 0 ≤ ‖q‖ ^ (n * (n + 1)) := pow_nonneg (norm_nonneg q) _
  have hC : 0 ≤ ‖qPochInf (-a * q ^ (2 * n + 2)) q‖ := norm_nonneg _
  have hE : 0 ≤ ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ := norm_nonneg _
  have hK : 0 ≤ K ^ n := pow_nonneg hK0 n
  have hF : 0 ≤ ‖q‖ ^ (n ^ 2) := pow_nonneg (norm_nonneg q) _
  have hAB : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1)) ≤
      K ^ n * ‖q‖ ^ (n ^ 2) :=
    mul_le_mul hH hweight hB hK
  have hABC : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1)) *
      ‖qPochInf (-a * q ^ (2 * n + 2)) q‖ ≤ (K ^ n * ‖q‖ ^ (n ^ 2)) * Ct :=
    mul_le_mul hAB hneg hC (mul_nonneg hK hF)
  have hABCE : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ * ‖q‖ ^ (n * (n + 1)) *
      ‖qPochInf (-a * q ^ (2 * n + 2)) q‖ * ‖(qPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
      (K ^ n * ‖q‖ ^ (n ^ 2)) * Ct * Cq :=
    mul_le_mul hABC hQinv hE (mul_nonneg (mul_nonneg hK hF) hCt0)
  refine hABCE.trans (le_of_eq ?_)
  simp only [D, norm_pow]
  ring

private lemma summable_nodeRight (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
        (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) *
          qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨CA, hCA⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (a * q) q hq
  have hCA0 : 0 ≤ CA := (norm_nonneg _).trans (hCA 0)
  have hEuler : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  let Rb : ℝ := ‖b‖ + 1
  have hRb0 : 0 ≤ Rb := by dsimp [Rb]; positivity
  obtain ⟨Cb, hCb0, hCb⟩ :=
    RNotes.PartII.Chapter04.Entry_4_2_16.exists_denominatorTail_norm_bound (q ^ 2) hq2 Rb hRb0
  let K : ℝ := (‖b‖ + ‖a ^ 2 * q ^ 2‖) * ‖a‖
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  let D : ℝ := CA * (1 + ‖a‖) * Cb * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ => D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  have hH : ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ ≤
      (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n := by
    rw [ch04ScaledPoch_eq_scaledFinitePoch]
    have h := RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
      b (-(a ^ 2 * q ^ 2)) (q ^ 2) hq2 n
    have hbase : ‖b‖ + ‖-(a ^ 2 * q ^ 2)‖ = ‖b‖ + ‖a ^ 2 * q ^ 2‖ := by
      simp only [norm_neg]
    rwa [hbase] at h
  have hP : ‖qPoch (a * q) q n‖ ≤ CA := by
    rw [qPoch_eq_finite]
    exact hCA n
  have hfactor : ‖1 - a * q ^ (2 * n + 1)‖ ≤ 1 + ‖a‖ := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (2 * n + 1)‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖q‖ ^ (2 * n + 1) := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 1 + ‖a‖ := by
        have hqpow : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        nlinarith [mul_le_of_le_one_right (norm_nonneg a) hqpow]
  have hweight : ‖q‖ ^ (n * (5 * n + 3) / 2) ≤ ‖q‖ ^ (n ^ 2) := by
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by
      have h1 : 2 * n ^ 2 ≤ n * (5 * n + 3) := by nlinarith
      omega)
  have hQinf : ‖qPochInf (b * q ^ (2 * n + 2)) (q ^ 2)‖ ≤ Cb := by
    rw [qPochInf_eq]
    change ‖RNotes.qPochhammerInfinity (b * q ^ (2 * n + 2)) (q ^ 2)‖ ≤ Cb
    have h := hCb (-b) (by dsimp [Rb]; simp only [norm_neg]; linarith) n
    rwa [← RNotes.PartII.Chapter04.Entry_4_3_5.bTail_eq_denominatorTail] at h
  have hQinv : ‖(qPoch q q n)⁻¹‖ ≤ Cq := by
    rw [qPoch_eq_finite]
    simpa [norm_inv] using hCq n
  simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  have hA : 0 ≤ ‖qPoch (a * q) q n‖ := norm_nonneg _
  have hB : 0 ≤ ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ := norm_nonneg _
  have hC : 0 ≤ ‖1 - a * q ^ (2 * n + 1)‖ := norm_nonneg _
  have hD : 0 ≤ ‖a‖ ^ n := pow_nonneg (norm_nonneg a) n
  have hE : 0 ≤ ‖q‖ ^ (n * (5 * n + 3) / 2) := pow_nonneg (norm_nonneg q) _
  have hF : 0 ≤ ‖qPochInf (b * q ^ (2 * n + 2)) (q ^ 2)‖ := norm_nonneg _
  have hG : 0 ≤ ‖(qPoch q q n)⁻¹‖ := norm_nonneg _
  have hbase : 0 ≤ (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n := pow_nonneg (by positivity) n
  have hE' : 0 ≤ ‖q‖ ^ (n ^ 2) := pow_nonneg (norm_nonneg q) _
  have h1 : ‖qPoch (a * q) q n‖ * ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ ≤
      CA * (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n :=
    mul_le_mul hP hH hB hCA0
  have h2 : ‖qPoch (a * q) q n‖ * ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
      ‖1 - a * q ^ (2 * n + 1)‖ ≤
      (CA * (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n) * (1 + ‖a‖) :=
    mul_le_mul h1 hfactor hC (mul_nonneg hCA0 hbase)
  have h3 : ‖qPoch (a * q) q n‖ * ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
      ‖1 - a * q ^ (2 * n + 1)‖ * ‖a‖ ^ n ≤
      ((CA * (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n) * (1 + ‖a‖)) * ‖a‖ ^ n :=
    mul_le_mul h2 le_rfl hD (mul_nonneg (mul_nonneg hCA0 hbase) (by positivity))
  have h4 : ‖qPoch (a * q) q n‖ * ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
      ‖1 - a * q ^ (2 * n + 1)‖ * ‖a‖ ^ n * ‖q‖ ^ (n * (5 * n + 3) / 2) ≤
      (((CA * (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n) * (1 + ‖a‖)) * ‖a‖ ^ n) * ‖q‖ ^ (n ^ 2) :=
    mul_le_mul h3 hweight hE (mul_nonneg (mul_nonneg (mul_nonneg hCA0 hbase) (by positivity)) hD)
  have h5 : ‖qPoch (a * q) q n‖ * ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
      ‖1 - a * q ^ (2 * n + 1)‖ * ‖a‖ ^ n * ‖q‖ ^ (n * (5 * n + 3) / 2) *
      ‖qPochInf (b * q ^ (2 * n + 2)) (q ^ 2)‖ ≤
      ((((CA * (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n) * (1 + ‖a‖)) * ‖a‖ ^ n) * ‖q‖ ^ (n ^ 2)) * Cb :=
    mul_le_mul h4 hQinf hF
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCA0 hbase) (by positivity)) hD) hE')
  have h6 : ‖qPoch (a * q) q n‖ * ‖ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
      ‖1 - a * q ^ (2 * n + 1)‖ * ‖a‖ ^ n * ‖q‖ ^ (n * (5 * n + 3) / 2) *
      ‖qPochInf (b * q ^ (2 * n + 2)) (q ^ 2)‖ * ‖(qPoch q q n)⁻¹‖ ≤
      (((((CA * (‖b‖ + ‖a ^ 2 * q ^ 2‖) ^ n) * (1 + ‖a‖)) * ‖a‖ ^ n) * ‖q‖ ^ (n ^ 2)) * Cb) * Cq :=
    mul_le_mul h5 hQinv hG
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCA0 hbase) (by positivity)) hD) hE') hCb0)
  refine h6.trans (le_of_eq ?_)
  simp only [D, K, norm_pow, mul_pow]
  ring

end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n) ∧
    HasSum (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n)) := by
  have hleft : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n) :=
    summable_nodeLeft a b q hq
  have hrightSummable : Summable (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n) :=
    summable_nodeRight a b q hq
  have hright : HasSum (fun n : ℕ =>
      qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) * qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n)
      ((qPochInf (a * q) q) * (∑' n : ℕ,
        (-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) * qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n)) := by
    apply (Summable.hasSum_iff hrightSummable).mpr
    have hcleared := RNotes.PartII.Chapter04.Entry_4_3_5.entry435_cleared_identity a b q hq
    have hleftTerm : ∀ n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_5.clearedLeftTerm a b q n =
        qPochInf (a * q) q *
          ((-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) *
            qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n) := by
      intro n
      rw [ch04ScaledPoch_eq_H435]
      simp only [RNotes.PartII.Chapter04.Entry_4_3_5.clearedLeftTerm,
        RNotes.PartII.Chapter04.Entry_4_3_5.H435,
        RNotes.PartII.Chapter04.Entry_4_3_5.aPositiveInfinity,
        RNotes.PartII.Chapter04.Entry_4_3_5.aNegativeTail,
        qPochInf_eq, qPoch_eq_finite]
      ring
    have hrightTerm : ∀ n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_5.clearedRightTerm a b q n =
        qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
          (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) *
          qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n := by
      intro n
      rw [ch04ScaledPoch_eq_H435]
      simp only [RNotes.PartII.Chapter04.Entry_4_3_5.clearedRightTerm,
        RNotes.PartII.Chapter04.Entry_4_3_5.H435,
        RNotes.PartII.Chapter04.Entry_4_3_5.bTail,
        qPochInf_eq, qPoch_eq_finite]
    simp only [RNotes.PartII.Chapter04.Entry_4_3_5.clearedStatement,
      RNotes.PartII.Chapter04.Entry_4_3_5.clearedLeftSeries,
      RNotes.PartII.Chapter04.Entry_4_3_5.clearedRightSeries] at hcleared
    rw [show (∑' n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_5.clearedLeftTerm a b q n) =
        ∑' n : ℕ, qPochInf (a * q) q *
          ((-1 : ℂ) ^ n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n * q ^ (n * (n + 1)) *
            qPochInf (-a * q ^ (2 * n + 2)) q / qPoch (q ^ 2) (q ^ 2) n) from by
          apply tsum_congr
          intro n
          exact hleftTerm n] at hcleared
    rw [show (∑' n : ℕ, RNotes.PartII.Chapter04.Entry_4_3_5.clearedRightTerm a b q n) =
        ∑' n : ℕ, qPoch (a * q) q n * ch04ScaledPoch b (a ^ 2 * q ^ 2) (q ^ 2) n *
          (1 - a * q ^ (2 * n + 1)) * a ^ n * q ^ (n * (5 * n + 3) / 2) *
          qPochInf (b * q ^ (2 * n + 2)) (q ^ 2) / qPoch q q n from by
          apply tsum_congr
          intro n
          exact hrightTerm n] at hcleared
    rw [tsum_mul_left] at hcleared
    exact hcleared.symm
  exact ⟨hleft, hright⟩
