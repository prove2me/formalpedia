-- Prove2me | Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
-- name    : RNotes_P2M_PartI_cubic_cf_dissection_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T03:55:25.543219+00:00
-- url     : https://prove2.me/theorems/0d017ddb-9cc9-5d09-8d0c-cdda4335737b
-- title:
--   Lost Notebook formalization support module P2M.PartI.cubic_cf_dissection
-- statement:
--   Support module `RNotes.P2M.PartI.cubic_cf_dissection` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 59 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.cubic_cf_dissection of the rnote repository at 84838065.

import Definitions.hex_5e.hex_bd.Def_RNotes_P2M_PartI_entry_3_3_1_a_r2
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000

open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

noncomputable section

/-- The cubic theta factor `H(q) = (q;q^2)_∞ / (q^3;q^6)_∞^3`. -/
noncomputable def H (q : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity q (q^2) / (RNotes.qPochhammerInfinity (q^3) (q^6))^3

/-- Lemma 61: `ch03CubicConverges (r^2)` when `‖r‖ < 1`. -/
theorem converges_square_parameter (r : ℂ) (hr : ‖r‖ < 1) :
    ch03CubicConverges (r^2) := by
  have hr2 : ‖r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  exact (entry_3_3_1_a (r^2) hr2).1

/-- Lemma 62: `H(q) * H(-q) = H(q^2)`. -/
theorem H_mul_H_neg (q : ℂ) (hq1 : ‖q‖ < 1) :
    H q * H (-q) = H (q^2) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq6 : ‖q^6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  unfold H
  have hneg2 : (-q)^2 = q^2 := by ring
  have hneg3 : (-q)^3 = -q^3 := by ring
  have hneg6 : (-q)^6 = q^6 := by ring
  rw [hneg2, hneg3, hneg6]
  rw [div_mul_div_comm]
  have h1 : RNotes.qPochhammerInfinity q (q^2) * RNotes.qPochhammerInfinity (-q) (q^2) =
      RNotes.qPochhammerInfinity (q^2) ((q^2)^2) :=
    RNotes.qPochhammerInfinity_mul_neg q (q^2) hq2
  have h2 : RNotes.qPochhammerInfinity (q^3) (q^6) * RNotes.qPochhammerInfinity (-q^3) (q^6) =
      RNotes.qPochhammerInfinity ((q^3)^2) ((q^6)^2) :=
    RNotes.qPochhammerInfinity_mul_neg (q^3) (q^6) hq6
  rw [← mul_pow, h2, h1]
  have e1 : (q^3)^2 = (q^2)^3 := by ring
  have e2 : (q^6)^2 = (q^2)^6 := by ring
  rw [e1, e2]

/-- The bilateral theta series `cubicT(q) = ∑_{n∈Z} (-1)^n q^{3n^2+2n}`. -/
noncomputable def cubicT (q : ℂ) : ℂ := ∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n+2*n)

/-- The bilateral theta series `Φ(q) = ∑_{n∈Z} (-1)^n q^{3n^2}`. -/
noncomputable def Phi (q : ℂ) : ℂ := ∑' n : ℤ, (-1:ℂ)^n * q^(3*n*n)

/-- Lemma 63: `H(q) = cubicT(q) / Φ(q)`. -/
theorem H_eq_T_div_Phi (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    H q = cubicT q / Phi q := by
  have hQ6 : ‖q^6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hD : RNotes.qPochhammerInfinity (q^3) (q^6) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hQ6
    · intro n
      rw [RNotes.qPochhammerFactor]
      have h : q^3 * (q^6)^n = q^(6*n+3) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_add]; congr 1; ring
      rw [h]
      exact one_sub_pow_ne_zero q hq1 (6*n+3) (by omega)
  have hP : RNotes.qPochhammerInfinity (q^6) (q^6) ≠ 0 := (qPoch_inf_ne_zero (q^6) hQ6).1
  have hT : cubicT q = RNotes.qPochhammerInfinity q (q^6) * RNotes.qPochhammerInfinity (q^5) (q^6) *
      RNotes.qPochhammerInfinity (q^6) (q^6) := S1_bilateral_JTP q hq hq1
  have hPhi : Phi q = RNotes.qPochhammerInfinity (q^3) (q^6) * RNotes.qPochhammerInfinity (q^3) (q^6) *
      RNotes.qPochhammerInfinity (q^6) (q^6) := S0_bilateral_JTP q hq hq1
  have hmod := qPochhammerInfinity_q_sq_eq_mod_three q hq1
  unfold H
  rw [hT, hPhi, hmod]
  field_simp [hD, hP]

/-- Lemma 64: `Φ(q) * Φ(-q) = Φ(q^2)^2`. -/
theorem Phi_mul_Phi_neg (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Phi q * Phi (-q) = Phi (q^2)^2 := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hq6 : ‖q^6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hneg3 : (-q)^3 = -q^3 := by ring
  have hneg6 : (-q)^6 = q^6 := by ring
  have hqprod : Phi q = RNotes.qPochhammerInfinity (q^3) (q^6)^2 *
      RNotes.qPochhammerInfinity (q^6) (q^6) := by
    have h := S0_bilateral_JTP q hq hq1
    unfold Phi
    rw [h]
    ring
  have hnegprod : Phi (-q) = RNotes.qPochhammerInfinity (-q^3) (q^6)^2 *
      RNotes.qPochhammerInfinity (q^6) (q^6) := by
    have h := S0_bilateral_JTP (-q) (neg_ne_zero.mpr hq) (by simpa using hq1)
    unfold Phi
    rw [h, hneg3, hneg6]
    ring
  have hq2prod : Phi (q^2) = RNotes.qPochhammerInfinity (q^6) (q^12)^2 *
      RNotes.qPochhammerInfinity (q^12) (q^12) := by
    have h := S0_bilateral_JTP (q^2) (pow_ne_zero 2 hq) hq2
    unfold Phi
    have e1 : (q^2)^3 = q^6 := by ring
    have e2 : (q^2)^6 = q^12 := by ring
    rw [h, e1, e2]
    ring
  have hAB : RNotes.qPochhammerInfinity (q^3) (q^6) * RNotes.qPochhammerInfinity (-q^3) (q^6) =
      RNotes.qPochhammerInfinity (q^6) (q^12) := by
    have h := RNotes.qPochhammerInfinity_mul_neg (q^3) (q^6) hq6
    have e1 : (q^3)^2 = q^6 := by ring
    have e2 : (q^6)^2 = q^12 := by ring
    rw [e1, e2] at h
    exact h
  have hPP : RNotes.qPochhammerInfinity (q^6) (q^6) =
      RNotes.qPochhammerInfinity (q^6) (q^12) * RNotes.qPochhammerInfinity (q^12) (q^12) := by
    have h := RNotes.qPochhammerInfinity_even_odd (q^6) (q^6) hq6
    have e1 : (q^6)^2 = q^12 := by ring
    have e2 : q^6 * q^6 = q^12 := by ring
    rw [e1, e2] at h
    exact h
  calc
    Phi q * Phi (-q)
        = (RNotes.qPochhammerInfinity (q^3) (q^6) * RNotes.qPochhammerInfinity (-q^3) (q^6))^2 *
            RNotes.qPochhammerInfinity (q^6) (q^6)^2 := by
          rw [hqprod, hnegprod]; ring
    _ = RNotes.qPochhammerInfinity (q^6) (q^12)^2 *
          RNotes.qPochhammerInfinity (q^6) (q^6)^2 := by rw [hAB]
    _ = RNotes.qPochhammerInfinity (q^6) (q^12)^2 *
          (RNotes.qPochhammerInfinity (q^6) (q^12) * RNotes.qPochhammerInfinity (q^12) (q^12))^2 := by
          rw [hPP]
    _ = (RNotes.qPochhammerInfinity (q^6) (q^12)^2 *
          RNotes.qPochhammerInfinity (q^12) (q^12))^2 := by ring
    _ = Phi (q^2)^2 := by rw [hq2prod]

/-- Summability of the Gaussian majorant `‖q‖^(3n^2+2n)` over `ℤ`. -/
lemma summable_norm_gauss_int_3_2 (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => ‖q‖ ^ (3*n*n+2*n)) := by
  apply Summable.of_nat_of_neg_add_one
  · have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 2 (by norm_num)
    simp only [one_pow, one_mul] at h
    refine h.congr (fun n => ?_)
    have hcast : 3*(n:ℤ)*(n:ℤ)+2*(n:ℤ) = ((3*n*n+2*n : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast]
  · have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 4 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(3*n*n+4*n+1)) :=
      (h.mul_left ‖q‖).congr (fun n => by rw [← pow_succ'])
    refine h'.congr (fun n => ?_)
    have hcast : 3*(-((n:ℤ)+1))*(-((n:ℤ)+1))+2*(-((n:ℤ)+1)) =
        ((3*n*n+4*n+1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast]

/-- Summability of the Gaussian majorant `‖q‖^(3n^2)` over `ℤ`. -/
lemma summable_norm_gauss_int_3_0 (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => ‖q‖ ^ (3*n*n)) := by
  apply Summable.of_nat_of_neg_add_one
  · have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 0 (by norm_num)
    have h' : Summable (fun n : ℕ => ‖q‖^(3*n*n)) := by simpa using h
    refine h'.congr (fun n => ?_)
    have hcast : 3*(n:ℤ)*(n:ℤ) = ((3*n*n : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast]
  · have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 3 6 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(3*(n+1)*(n+1))) :=
      (h.mul_left (‖q‖^3)).congr (fun n => by rw [← pow_add]; congr 1; ring)
    refine h'.congr (fun n => ?_)
    have hcast : 3*(-((n:ℤ)+1))*(-((n:ℤ)+1)) = ((3*(n+1)*(n+1) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hcast, zpow_natCast]

/-- The bilateral series `cubicT` is summable. -/
lemma summable_T (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-1:ℂ)^n * q^(3*n*n+2*n)) := by
  apply Summable.of_norm
  refine (summable_norm_gauss_int_3_2 q hq1).congr (fun n => ?_)
  rw [norm_mul]
  simp [norm_zpow]

/-- The bilateral series `Φ` is summable. -/
lemma summable_Phi (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-1:ℂ)^n * q^(3*n*n)) := by
  apply Summable.of_norm
  refine (summable_norm_gauss_int_3_0 q hq1).congr (fun n => ?_)
  rw [norm_mul]
  simp [norm_zpow]

/-- The double series behind `cubicT(q) * Φ(q)` is summable. -/
lemma summable_T_mul_Phi (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun x : ℤ × ℤ =>
      ((-1:ℂ)^x.1 * q^(3*x.1*x.1+2*x.1)) * ((-1:ℂ)^x.2 * q^(3*x.2*x.2))) := by
  apply Summable.of_norm
  have hf := (summable_T q hq1).norm
  have hg := (summable_Phi q hq1).norm
  have hprod : Summable (fun x : ℤ × ℤ =>
      ‖(-1:ℂ)^x.1 * q^(3*x.1*x.1+2*x.1)‖ * ‖(-1:ℂ)^x.2 * q^(3*x.2*x.2)‖) := by
    rw [summable_prod_of_nonneg (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    constructor
    · intro x
      simpa using hg.mul_left (‖(-1:ℂ)^x * q^(3*x*x+2*x)‖)
    · have h : (fun x : ℤ => ∑' y : ℤ,
          ‖(-1:ℂ)^x * q^(3*x*x+2*x)‖ * ‖(-1:ℂ)^y * q^(3*y*y)‖) =
          fun x : ℤ => ‖(-1:ℂ)^x * q^(3*x*x+2*x)‖ *
            (∑' y : ℤ, ‖(-1:ℂ)^y * q^(3*y*y)‖) := by
        funext x
        rw [tsum_mul_left]
      rw [h]
      exact hf.mul_right _
  refine hprod.congr (fun x => ?_)
  exact (norm_mul ((-1:ℂ)^x.1 * q^(3*x.1*x.1+2*x.1)) ((-1:ℂ)^x.2 * q^(3*x.2*x.2))).symm

/-- `Φ(-q) = ∑ q^{3n^2}`. -/
lemma Phi_neg_eq (q : ℂ) :
    Phi (-q) = ∑' n : ℤ, q^(3*n*n) := by
  unfold Phi
  refine tsum_congr (fun n => ?_)
  rw [show (-q : ℂ) = (-1) * q by ring, mul_zpow]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
  have hpar : Even (n + 3*n*n) := by
    have h : n + 3*n*n = n * (3*n+1) := by ring
    rw [h]
    rcases Int.even_or_odd n with hn | ⟨k, hk⟩
    · exact hn.mul_right (3*n+1)
    · have hodd : Even (3*n+1) := by
        use 3*k+2
        rw [hk]; ring
      exact hodd.mul_left n
  rw [hpar.neg_one_zpow, one_mul]

/-- `cubicT(-q) = ∑ q^{3n^2+2n}`. -/
lemma T_neg_eq (q : ℂ) :
    cubicT (-q) = ∑' n : ℤ, q^(3*n*n+2*n) := by
  unfold cubicT
  refine tsum_congr (fun n => ?_)
  rw [show (-q : ℂ) = (-1) * q by ring, mul_zpow]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
  have hpar : Even (n + (3*n*n+2*n)) := by
    have h : n + (3*n*n+2*n) = 3 * (n * (n+1)) := by ring
    rw [h]
    exact (Int.even_mul_succ_self n).mul_left 3
  rw [hpar.neg_one_zpow, one_mul]

/-- Pointwise parity identity for the theta difference. -/
lemma parity_summand (q : ℂ) (n m : ℤ) :
    ((-1:ℂ)^n - (-1:ℂ)^m) * q^(3*n*n+2*n+3*m*m) =
      2 * (if Even n ∧ Odd m then q^(3*n*n+2*n+3*m*m) else 0)
      - 2 * (if Odd n ∧ Even m then q^(3*n*n+2*n+3*m*m) else 0) := by
  classical
  rcases Int.even_or_odd n with hn | hn <;> rcases Int.even_or_odd m with hm | hm
  · have hnn : ¬ Odd n := Int.not_odd_iff_even.mpr hn
    have hnm : ¬ Odd m := Int.not_odd_iff_even.mpr hm
    simp only [hn.neg_one_zpow, hm.neg_one_zpow, hnn, hnm, hn, hm,
      and_true, true_and, and_false, false_and, if_true, if_false]
    ring
  · have hnn : ¬ Odd n := Int.not_odd_iff_even.mpr hn
    simp only [hn.neg_one_zpow, hm.neg_one_zpow, hnn, hn, hm,
      and_true, true_and, and_false, false_and, if_true, if_false]
    ring
  · have hnm : ¬ Odd m := Int.not_odd_iff_even.mpr hm
    simp only [hn.neg_one_zpow, hm.neg_one_zpow, hnm, hn, hm,
      and_true, true_and, and_false, false_and, if_true, if_false]
    ring
  · have hne : ¬ Even n := Int.not_even_iff_odd.mpr hn
    have hme : ¬ Even m := Int.not_even_iff_odd.mpr hm
    simp only [hn.neg_one_zpow, hm.neg_one_zpow, hne, hme, hn, hm,
      and_true, true_and, and_false, false_and, if_true, if_false]
    ring

/-- `3n^2 + 2n ≥ 0` for all integers `n`. -/
lemma three_n_sq_add_two_n_nonneg (n : ℤ) : 0 ≤ 3*n*n + 2*n := by
  have h : 3*n*n + 2*n = n * (3*n + 2) := by ring
  rw [h]
  by_cases hn : 0 ≤ n
  · exact mul_nonneg hn (by omega)
  · have hn' : n ≤ 0 := le_of_lt (lt_of_not_ge hn)
    have h2 : 3*n + 2 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos hn' h2

/-- `6n^2 + 4n ≥ 0` for all integers `n`. -/
lemma six_n_sq_add_four_n_nonneg (n : ℤ) : 0 ≤ 6*n*n + 4*n := by
  have h := three_n_sq_add_two_n_nonneg n
  nlinarith

/-- Product of integer powers with nonnegative exponents, over `ℂ`. -/
lemma zpow_add_of_nonneg_complex {q : ℂ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q^a * q^b = q^(a+b) := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  rw [← ha', ← hb']
  have hsum : ((a.toNat : ℤ) + (b.toNat : ℤ)) = ((a.toNat + b.toNat : ℕ) : ℤ) := by
    push_cast; ring
  rw [hsum]
  simp only [zpow_natCast, pow_add]

/-- Product of integer powers with nonnegative exponents, over `ℝ`. -/
lemma zpow_add_of_nonneg_real {x : ℝ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x^a * x^b = x^(a+b) := by
  have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha
  have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
  rw [← ha', ← hb']
  have hsum : ((a.toNat : ℤ) + (b.toNat : ℤ)) = ((a.toNat + b.toNat : ℕ) : ℤ) := by
    push_cast; ring
  rw [hsum]
  simp only [zpow_natCast, pow_add]

/-- Summability of `q^(3n^2)` over `ℤ`. -/
lemma summable_Phi_neg (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => q^(3*n*n)) := by
  apply Summable.of_norm
  refine (summable_norm_gauss_int_3_0 q hq1).congr (fun n => ?_)
  simp [norm_zpow]

/-- Summability of `q^(3n^2+2n)` over `ℤ`. -/
lemma summable_T_neg (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => q^(3*n*n+2*n)) := by
  apply Summable.of_norm
  refine (summable_norm_gauss_int_3_2 q hq1).congr (fun n => ?_)
  simp [norm_zpow]

/-- Product of two summable (in norm) sequences is summable over `ℤ × ℤ`. -/
lemma summable_prod_of_summable_norm (f g : ℤ → ℂ)
    (hf : Summable (fun n => ‖f n‖)) (hg : Summable (fun n => ‖g n‖)) :
    Summable (fun x : ℤ × ℤ => f x.1 * g x.2) := by
  apply Summable.of_norm
  have hnorm : (fun x : ℤ × ℤ => ‖f x.1 * g x.2‖) =
      fun x : ℤ × ℤ => ‖f x.1‖ * ‖g x.2‖ := by
    funext x; rw [norm_mul]
  rw [hnorm]
  rw [summable_prod_of_nonneg (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  constructor
  · intro x
    exact hg.mul_left (‖f x‖)
  · have h : (fun x : ℤ => ∑' y : ℤ, ‖f x‖ * ‖g y‖) =
        fun x : ℤ => ‖f x‖ * (∑' y : ℤ, ‖g y‖) := by
      funext x
      rw [tsum_mul_left]
    rw [h]
    exact hf.mul_right _

/-- Summability of the double series for `cubicT(q) * Φ(-q)`. -/
lemma summable_T_mul_Phi_neg (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun x : ℤ × ℤ =>
      ((-1:ℂ)^x.1 * q^(3*x.1*x.1+2*x.1)) * q^(3*x.2*x.2)) :=
  summable_prod_of_summable_norm
    (fun n => (-1:ℂ)^n * q^(3*n*n+2*n)) (fun n => q^(3*n*n))
    (summable_T q hq1).norm (summable_Phi_neg q hq1).norm

/-- Summability of the double series for `cubicT(-q) * Φ(q)`. -/
lemma summable_T_neg_mul_Phi (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun x : ℤ × ℤ =>
      q^(3*x.1*x.1+2*x.1) * ((-1:ℂ)^x.2 * q^(3*x.2*x.2))) :=
  summable_prod_of_summable_norm
    (fun n => q^(3*n*n+2*n)) (fun n => (-1:ℂ)^n * q^(3*n*n))
    (summable_T_neg q hq1).norm (summable_Phi q hq1).norm

/-- Lemma 65 (first part): double-sum form of `cubicT(q) * Φ(-q)`. -/
lemma T_mul_Phi_neg_eq_double (q : ℂ) (hq1 : ‖q‖ < 1) :
    cubicT q * Phi (-q) = ∑' x : ℤ × ℤ,
      ((-1:ℂ)^x.1 * q^(3*x.1*x.1+2*x.1)) * q^(3*x.2*x.2) := by
  rw [Phi_neg_eq]
  unfold cubicT
  exact Summable.tsum_mul_tsum (f := fun n : ℤ => (-1:ℂ)^n * q^(3*n*n+2*n))
    (g := fun n : ℤ => q^(3*n*n)) (summable_T q hq1) (summable_Phi_neg q hq1)
    (summable_T_mul_Phi_neg q hq1)

/-- Lemma 65 (second part): double-sum form of `cubicT(-q) * Φ(q)`. -/
lemma T_neg_mul_Phi_eq_double (q : ℂ) (hq1 : ‖q‖ < 1) :
    cubicT (-q) * Phi q = ∑' x : ℤ × ℤ,
      q^(3*x.1*x.1+2*x.1) * ((-1:ℂ)^x.2 * q^(3*x.2*x.2)) := by
  rw [T_neg_eq]
  unfold Phi
  exact Summable.tsum_mul_tsum (f := fun n : ℤ => q^(3*n*n+2*n))
    (g := fun n : ℤ => (-1:ℂ)^n * q^(3*n*n)) (summable_T_neg q hq1) (summable_Phi q hq1)
    (summable_T_neg_mul_Phi q hq1)

/-- Pointwise form of the parity identity for the theta difference. -/
lemma parity_summand' (q : ℂ) (n m : ℤ) :
    ((-1:ℂ)^n * q^(3*n*n+2*n)) * q^(3*m*m)
      - q^(3*n*n+2*n) * ((-1:ℂ)^m * q^(3*m*m))
    = 2 * (if Even n ∧ Odd m then q^(3*n*n+2*n+3*m*m) else 0)
      - 2 * (if Odd n ∧ Even m then q^(3*n*n+2*n+3*m*m) else 0) := by
  have h := parity_summand q n m
  have h1 : q^(3*n*n+2*n) * q^(3*m*m) = q^(3*n*n+2*n+3*m*m) :=
    zpow_add_of_nonneg_complex (three_n_sq_add_two_n_nonneg n) (by nlinarith [sq_nonneg m])
  calc
    ((-1:ℂ)^n * q^(3*n*n+2*n)) * q^(3*m*m)
        - q^(3*n*n+2*n) * ((-1:ℂ)^m * q^(3*m*m))
        = ((-1:ℂ)^n - (-1:ℂ)^m) * (q^(3*n*n+2*n) * q^(3*m*m)) := by ring
    _ = ((-1:ℂ)^n - (-1:ℂ)^m) * q^(3*n*n+2*n+3*m*m) := by rw [h1]
    _ = 2 * (if Even n ∧ Odd m then q^(3*n*n+2*n+3*m*m) else 0)
        - 2 * (if Odd n ∧ Even m then q^(3*n*n+2*n+3*m*m) else 0) := h

/-- Summability of the Gaussian majorant over `ℤ × ℤ`. -/
lemma summable_gauss_prod (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun x : ℤ × ℤ => ‖q‖^(3*x.1*x.1+2*x.1+3*x.2*x.2)) := by
  have hf : Summable (fun n : ℤ => ‖q‖^(3*n*n+2*n)) := summable_norm_gauss_int_3_2 q hq1
  have hg : Summable (fun n : ℤ => ‖q‖^(3*n*n)) := summable_norm_gauss_int_3_0 q hq1
  have hprod : (fun x : ℤ × ℤ => ‖q‖^(3*x.1*x.1+2*x.1+3*x.2*x.2)) =
      fun x : ℤ × ℤ => ‖q‖^(3*x.1*x.1+2*x.1) * ‖q‖^(3*x.2*x.2) := by
    funext x
    exact (zpow_add_of_nonneg_real (three_n_sq_add_two_n_nonneg x.1)
      (show (0:ℤ) ≤ 3*x.2*x.2 by nlinarith [sq_nonneg x.2])).symm
  rw [hprod]
  rw [summable_prod_of_nonneg (fun x =>
    mul_nonneg (zpow_nonneg (norm_nonneg q) _) (zpow_nonneg (norm_nonneg q) _))]
  constructor
  · intro x
    exact hg.mul_left (‖q‖^(3*x*x+2*x))
  · have h : (fun x : ℤ => ∑' y : ℤ, ‖q‖^(3*x*x+2*x) * ‖q‖^(3*y*y)) =
        fun x : ℤ => ‖q‖^(3*x*x+2*x) * (∑' y : ℤ, ‖q‖^(3*y*y)) := by
      funext x
      rw [tsum_mul_left]
    rw [h]
    exact hf.mul_right _

/-- Summability of an indicator of a parity condition times the Gaussian majorant. -/
lemma summable_indicator_gauss (q : ℂ) (hq1 : ‖q‖ < 1) (P : ℤ × ℤ → Prop)
    [DecidablePred P] :
    Summable (fun x : ℤ × ℤ =>
      if P x then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0) := by
  apply Summable.of_norm_bounded (summable_gauss_prod q hq1)
  intro x
  by_cases hP : P x
  · simp [hP, norm_zpow]
  · simp [hP, zpow_nonneg (norm_nonneg q) _]

/-- Lemma 66: parity split of the theta difference. -/
theorem theta_difference_parity_split (q : ℂ) (hq1 : ‖q‖ < 1) :
    cubicT q * Phi (-q) - cubicT (-q) * Phi q =
      2 * (∑' x : ℤ × ℤ,
        (if Even x.1 ∧ Odd x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0))
      - 2 * (∑' x : ℤ × ℤ,
        (if Odd x.1 ∧ Even x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0)) := by
  rw [T_mul_Phi_neg_eq_double q hq1, T_neg_mul_Phi_eq_double q hq1]
  rw [← ((summable_T_mul_Phi_neg q hq1).hasSum.sub
    (summable_T_neg_mul_Phi q hq1).hasSum).tsum_eq]
  rw [show (fun x : ℤ × ℤ =>
      ((-1:ℂ)^x.1 * q^(3*x.1*x.1+2*x.1)) * q^(3*x.2*x.2)
      - q^(3*x.1*x.1+2*x.1) * ((-1:ℂ)^x.2 * q^(3*x.2*x.2)))
      = (fun x : ℤ × ℤ =>
        2 * (if Even x.1 ∧ Odd x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0)
        - 2 * (if Odd x.1 ∧ Even x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0)) by
    funext x
    exact parity_summand' q x.1 x.2]
  have hA : Summable (fun x : ℤ × ℤ =>
      if Even x.1 ∧ Odd x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0) :=
    summable_indicator_gauss q hq1 _
  have hB : Summable (fun x : ℤ × ℤ =>
      if Odd x.1 ∧ Even x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0) :=
    summable_indicator_gauss q hq1 _
  exact ((hA.hasSum.mul_left 2).sub (hB.hasSum.mul_left 2)).tsum_eq

/-- The forward map `(u,v) ↦ (2u, 2v+1)`. -/
def evenOddToFun (p : ℤ × ℤ) : {p : ℤ × ℤ // Even p.1 ∧ Odd p.2} :=
  ⟨(2*p.1, 2*p.2+1), by exact ⟨⟨p.1, by ring⟩, ⟨p.2, by ring⟩⟩⟩

/-- The inverse map `(r,s) ↦ (r/2, (s-1)/2)`. -/
def evenOddInvFun (p : {p : ℤ × ℤ // Even p.1 ∧ Odd p.2}) : ℤ × ℤ :=
  (p.val.1 / 2, (p.val.2 - 1) / 2)

/-- The bijection `(u,v) ↦ (2u, 2v+1)` from `ℤ×ℤ` to pairs with even first
and odd second coordinate. -/
def evenOddEquiv : ℤ × ℤ ≃ {p : ℤ × ℤ // Even p.1 ∧ Odd p.2} where
  toFun := evenOddToFun
  invFun := evenOddInvFun
  left_inv := by
    rintro ⟨u, v⟩
    change evenOddInvFun (evenOddToFun (u,v)) = (u,v)
    simp only [evenOddInvFun, evenOddToFun, Prod.mk.injEq]
    constructor <;> omega
  right_inv := by
    rintro ⟨⟨r, s⟩, ⟨hr, hs⟩⟩
    simp only at hr hs
    obtain ⟨u, rfl⟩ := hr
    obtain ⟨v, rfl⟩ := hs
    apply Subtype.ext
    simp only [evenOddInvFun, evenOddToFun, Prod.mk.injEq]
    constructor <;> omega

/-- The parity proof for the odd-lattice map. -/
def oddParityProof (u v : ℤ) : Odd ((-u + v) + (-u - v - 1)) := ⟨-u-1, by ring⟩

/-- The forward map `(u,v) ↦ (-u+v, -u-v-1)`. -/
def oddParityToFun (p : ℤ × ℤ) : {p : ℤ × ℤ // Odd (p.1 + p.2)} :=
  ⟨(-p.1 + p.2, -p.1 - p.2 - 1), oddParityProof p.1 p.2⟩

/-- The inverse map for the odd-lattice bijection. -/
def oddParityInvFun (p : {p : ℤ × ℤ // Odd (p.1 + p.2)}) : ℤ × ℤ :=
  let k := Classical.choose p.2
  (-(k+1), k - p.val.2)

/-- The bijection `(u,v) ↦ (-u+v, -u-v-1)` from `ℤ×ℤ` to pairs with odd sum. -/
def oddParityEquiv : ℤ × ℤ ≃ {p : ℤ × ℤ // Odd (p.1 + p.2)} where
  toFun := oddParityToFun
  invFun := oddParityInvFun
  left_inv := by
    rintro ⟨u, v⟩
    change oddParityInvFun (oddParityToFun (u,v)) = (u,v)
    simp only [oddParityInvFun, oddParityToFun, Prod.mk.injEq]
    have hk : Classical.choose (oddParityProof u v) = -u-1 := by
      have := Classical.choose_spec (oddParityProof u v)
      omega
    rw [hk]
    constructor <;> ring
  right_inv := by
    rintro ⟨⟨r, s⟩, hodd⟩
    obtain ⟨k, hk⟩ := hodd
    apply Subtype.ext
    change oddParityToFun (oddParityInvFun ⟨(r,s), ⟨k,hk⟩⟩) = (r,s)
    simp only [oddParityInvFun, oddParityToFun, Prod.mk.injEq]
    have hk' : Classical.choose (show Odd (r+s) from ⟨k,hk⟩) = k := by
      have := Classical.choose_spec (show Odd (r+s) from ⟨k,hk⟩)
      omega
    rw [hk']
    constructor <;> omega

/-- The parity proof for the even-lattice map. -/
def evenParityProof (u v : ℤ) : Even ((-u + v - 1) + (-u - v - 1)) := ⟨-u-1, by ring⟩

/-- The forward map `(u,v) ↦ (-u+v-1, -u-v-1)`. -/
def evenParityToFun (p : ℤ × ℤ) : {p : ℤ × ℤ // Even (p.1 + p.2)} :=
  ⟨(-p.1 + p.2 - 1, -p.1 - p.2 - 1), evenParityProof p.1 p.2⟩

/-- The inverse map for the even-lattice bijection. -/
def evenParityInvFun (p : {p : ℤ × ℤ // Even (p.1 + p.2)}) : ℤ × ℤ :=
  let k := Classical.choose p.2
  (-(k+1), k - p.val.2)

/-- The bijection `(u,v) ↦ (-u+v-1, -u-v-1)` from `ℤ×ℤ` to pairs with even sum. -/
def evenParityEquiv : ℤ × ℤ ≃ {p : ℤ × ℤ // Even (p.1 + p.2)} where
  toFun := evenParityToFun
  invFun := evenParityInvFun
  left_inv := by
    rintro ⟨u, v⟩
    change evenParityInvFun (evenParityToFun (u,v)) = (u,v)
    simp only [evenParityInvFun, evenParityToFun, Prod.mk.injEq]
    have hk : Classical.choose (evenParityProof u v) = -u-1 := by
      have := Classical.choose_spec (evenParityProof u v)
      omega
    rw [hk]
    constructor <;> ring
  right_inv := by
    rintro ⟨⟨r, s⟩, heven⟩
    obtain ⟨k, hk⟩ := heven
    apply Subtype.ext
    change evenParityToFun (evenParityInvFun ⟨(r,s), ⟨k,hk⟩⟩) = (r,s)
    simp only [evenParityInvFun, evenParityToFun, Prod.mk.injEq]
    have hk' : Classical.choose (show Even (r+s) from ⟨k,hk⟩) = k := by
      have := Classical.choose_spec (show Even (r+s) from ⟨k,hk⟩)
      omega
    rw [hk']
    constructor <;> omega

/-- The exponent identity for the odd lattice map. -/
lemma odd_exponent_identity (u v : ℤ) :
    3*(2*u)*(2*u) + 2*(2*u) + 3*(2*v+1)*(2*v+1)
      = 1 + 6*(-u+v)*(-u+v) + 4*(-u+v) + 6*(-u-v-1)*(-u-v-1) + 4*(-u-v-1) := by
  ring

/-- The exponent identity for the even lattice map. -/
lemma even_exponent_identity (u v : ℤ) :
    3*(2*u+1)*(2*u+1) + 2*(2*u+1) + 3*(2*v)*(2*v)
      = 1 + 6*(-u+v-1)*(-u+v-1) + 4*(-u+v-1) + 6*(-u-v-1)*(-u-v-1) + 4*(-u-v-1) := by
  ring

/-- Reindexing the odd-parity sum over the lattice. -/
lemma S_odd_reindex (q : ℂ) :
    (∑' x : ℤ × ℤ,
      (if Even x.1 ∧ Odd x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0))
    = ∑' x : ℤ × ℤ,
      (if Odd (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0) := by
  have hind : (∑' x : ℤ×ℤ,
      (if Even x.1 ∧ Odd x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0))
      = ∑' x : ℤ×ℤ, {p : ℤ×ℤ | Even p.1 ∧ Odd p.2}.indicator
          (fun p => q^(3*p.1*p.1+2*p.1+3*p.2*p.2)) x := by
    apply tsum_congr
    intro x
    simp [Set.indicator]
  rw [hind]
  rw [← tsum_subtype ({p : ℤ×ℤ | Even p.1 ∧ Odd p.2})
    (fun p => q^(3*p.1*p.1+2*p.1+3*p.2*p.2))]
  change (∑' p : {p : ℤ×ℤ // Even p.1 ∧ Odd p.2},
      q^(3*p.val.1*p.val.1+2*p.val.1+3*p.val.2*p.val.2))
    = ∑' x : ℤ × ℤ,
      (if Odd (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0)
  rw [← evenOddEquiv.tsum_eq
    (fun p : {p : ℤ×ℤ // Even p.1 ∧ Odd p.2} =>
      q^(3*p.val.1*p.val.1+2*p.val.1+3*p.val.2*p.val.2))]
  rw [show (fun u : ℤ×ℤ => q^(3*(evenOddEquiv u).val.1*(evenOddEquiv u).val.1
        +2*(evenOddEquiv u).val.1+3*(evenOddEquiv u).val.2*(evenOddEquiv u).val.2))
      = (fun u : ℤ×ℤ => q^(3*(2*u.1)*(2*u.1)+2*(2*u.1)+3*(2*u.2+1)*(2*u.2+1))) by
    funext u
    congr 1]
  rw [show (fun u : ℤ×ℤ => q^(3*(2*u.1)*(2*u.1)+2*(2*u.1)+3*(2*u.2+1)*(2*u.2+1)))
      = (fun u : ℤ×ℤ => q^(1+6*(oddParityEquiv u).val.1*(oddParityEquiv u).val.1
          +4*(oddParityEquiv u).val.1+6*(oddParityEquiv u).val.2*(oddParityEquiv u).val.2
          +4*(oddParityEquiv u).val.2)) by
    funext u
    congr 1
    have h1 : (oddParityEquiv u).val.1 = -u.1+u.2 := by
      simp [oddParityEquiv, oddParityToFun]
    have h2 : (oddParityEquiv u).val.2 = -u.1-u.2-1 := by
      simp [oddParityEquiv, oddParityToFun]
    rw [h1, h2]
    exact odd_exponent_identity u.1 u.2]
  rw [oddParityEquiv.tsum_eq
    (fun p : {p : ℤ×ℤ // Odd (p.1+p.2)} => q^(1+6*p.val.1*p.val.1+4*p.val.1+6*p.val.2*p.val.2+4*p.val.2))]
  rw [show (∑' (b : {p : ℤ×ℤ // Odd (p.1+p.2)}),
        q^(1+6*b.val.1*b.val.1+4*b.val.1+6*b.val.2*b.val.2+4*b.val.2))
      = ∑' x : ℤ×ℤ, {p : ℤ×ℤ | Odd (p.1+p.2)}.indicator
          (fun p => q^(1+6*p.1*p.1+4*p.1+6*p.2*p.2+4*p.2)) x from
    tsum_subtype ({p : ℤ×ℤ | Odd (p.1+p.2)})
      (fun p => q^(1+6*p.1*p.1+4*p.1+6*p.2*p.2+4*p.2))]
  apply tsum_congr
  intro x
  simp [Set.indicator]

/-- The forward map `(u,v) ↦ (2u+1, 2v)`. -/
def oddEvenToFun (p : ℤ × ℤ) : {p : ℤ × ℤ // Odd p.1 ∧ Even p.2} :=
  ⟨(2*p.1+1, 2*p.2), by exact ⟨⟨p.1, by ring⟩, ⟨p.2, by ring⟩⟩⟩

/-- The inverse map `(r,s) ↦ ((r-1)/2, s/2)`. -/
def oddEvenInvFun (p : {p : ℤ × ℤ // Odd p.1 ∧ Even p.2}) : ℤ × ℤ :=
  ((p.val.1 - 1) / 2, p.val.2 / 2)

/-- The bijection `(u,v) ↦ (2u+1, 2v)` from `ℤ×ℤ` to pairs with odd first
and even second coordinate. -/
def oddEvenEquiv : ℤ × ℤ ≃ {p : ℤ × ℤ // Odd p.1 ∧ Even p.2} where
  toFun := oddEvenToFun
  invFun := oddEvenInvFun
  left_inv := by
    rintro ⟨u, v⟩
    change oddEvenInvFun (oddEvenToFun (u,v)) = (u,v)
    simp only [oddEvenInvFun, oddEvenToFun, Prod.mk.injEq]
    constructor <;> omega
  right_inv := by
    rintro ⟨⟨r, s⟩, ⟨hr, hs⟩⟩
    simp only at hr hs
    obtain ⟨u, rfl⟩ := hr
    obtain ⟨v, rfl⟩ := hs
    apply Subtype.ext
    simp only [oddEvenInvFun, oddEvenToFun, Prod.mk.injEq]
    constructor <;> omega

/-- Reindexing the even-parity sum over the lattice. -/
lemma S_even_reindex (q : ℂ) :
    (∑' x : ℤ × ℤ,
      (if Odd x.1 ∧ Even x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0))
    = ∑' x : ℤ × ℤ,
      (if Even (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0) := by
  have hind : (∑' x : ℤ×ℤ,
      (if Odd x.1 ∧ Even x.2 then q^(3*x.1*x.1+2*x.1+3*x.2*x.2) else 0))
      = ∑' x : ℤ×ℤ, {p : ℤ×ℤ | Odd p.1 ∧ Even p.2}.indicator
          (fun p => q^(3*p.1*p.1+2*p.1+3*p.2*p.2)) x := by
    apply tsum_congr
    intro x
    simp [Set.indicator]
  rw [hind]
  rw [← tsum_subtype ({p : ℤ×ℤ | Odd p.1 ∧ Even p.2})
    (fun p => q^(3*p.1*p.1+2*p.1+3*p.2*p.2))]
  change (∑' p : {p : ℤ×ℤ // Odd p.1 ∧ Even p.2},
      q^(3*p.val.1*p.val.1+2*p.val.1+3*p.val.2*p.val.2))
    = ∑' x : ℤ × ℤ,
      (if Even (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0)
  rw [← oddEvenEquiv.tsum_eq
    (fun p : {p : ℤ×ℤ // Odd p.1 ∧ Even p.2} =>
      q^(3*p.val.1*p.val.1+2*p.val.1+3*p.val.2*p.val.2))]
  rw [show (fun u : ℤ×ℤ => q^(3*(oddEvenEquiv u).val.1*(oddEvenEquiv u).val.1
        +2*(oddEvenEquiv u).val.1+3*(oddEvenEquiv u).val.2*(oddEvenEquiv u).val.2))
      = (fun u : ℤ×ℤ => q^(3*(2*u.1+1)*(2*u.1+1)+2*(2*u.1+1)+3*(2*u.2)*(2*u.2))) by
    funext u
    congr 1]
  rw [show (fun u : ℤ×ℤ => q^(3*(2*u.1+1)*(2*u.1+1)+2*(2*u.1+1)+3*(2*u.2)*(2*u.2)))
      = (fun u : ℤ×ℤ => q^(1+6*(evenParityEquiv u).val.1*(evenParityEquiv u).val.1
          +4*(evenParityEquiv u).val.1+6*(evenParityEquiv u).val.2*(evenParityEquiv u).val.2
          +4*(evenParityEquiv u).val.2)) by
    funext u
    congr 1
    have h1 : (evenParityEquiv u).val.1 = -u.1+u.2-1 := by
      simp [evenParityEquiv, evenParityToFun]
    have h2 : (evenParityEquiv u).val.2 = -u.1-u.2-1 := by
      simp [evenParityEquiv, evenParityToFun]
    rw [h1, h2]
    exact even_exponent_identity u.1 u.2]
  rw [evenParityEquiv.tsum_eq
    (fun p : {p : ℤ×ℤ // Even (p.1+p.2)} => q^(1+6*p.val.1*p.val.1+4*p.val.1+6*p.val.2*p.val.2+4*p.val.2))]
  rw [show (∑' (b : {p : ℤ×ℤ // Even (p.1+p.2)}),
        q^(1+6*b.val.1*b.val.1+4*b.val.1+6*b.val.2*b.val.2+4*b.val.2))
      = ∑' x : ℤ×ℤ, {p : ℤ×ℤ | Even (p.1+p.2)}.indicator
          (fun p => q^(1+6*p.1*p.1+4*p.1+6*p.2*p.2+4*p.2)) x from
    tsum_subtype ({p : ℤ×ℤ | Even (p.1+p.2)})
      (fun p => q^(1+6*p.1*p.1+4*p.1+6*p.2*p.2+4*p.2))]
  apply tsum_congr
  intro x
  simp [Set.indicator]

/-- Summability of the Gaussian majorant `‖q‖^(6n^2+4n)` over `ℤ`. -/
lemma summable_norm_gauss_int_6_4 (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => ‖q‖^(6*n*n+4*n)) := by
  apply Summable.of_nat_of_neg_add_one
  · have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 6 4 (by norm_num)
    have h' : Summable (fun n : ℕ => ‖q‖^(6*n*n+4*n)) := by simpa using h
    refine h'.congr (fun n => ?_)
    have hcast : 6*(n:ℤ)*(n:ℤ) + 4*(n:ℤ) = ((6*n*n+4*n : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast]
  · have h := summable_exp_gauss ‖q‖ 1 (norm_nonneg q) hq1 (by norm_num) 6 8 (by norm_num)
    simp only [one_pow, one_mul] at h
    have h' : Summable (fun n : ℕ => ‖q‖^(6*n*n+8*n+2)) :=
      (h.mul_left (‖q‖^2)).congr (fun n => by rw [← pow_add]; congr 1; ring)
    refine h'.congr (fun n => ?_)
    have hcast : 6*(-((n:ℤ)+1))*(-((n:ℤ)+1)) + 4*(-((n:ℤ)+1)) =
        ((6*n*n+8*n+2 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_natCast]

/-- Summability of the Gaussian majorant for the reindexed exponent. -/
lemma summable_gauss_prod' (q : ℂ) (hq1 : ‖q‖ < 1) :
    Summable (fun x : ℤ×ℤ => ‖q‖^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2)) := by
  have hf : Summable (fun n : ℤ => ‖q‖^(6*n*n+4*n)) := summable_norm_gauss_int_6_4 q hq1
  have hprod : (fun x : ℤ×ℤ => ‖q‖^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2)) =
      fun x : ℤ×ℤ => ‖q‖ * (‖q‖^(6*x.1*x.1+4*x.1) * ‖q‖^(6*x.2*x.2+4*x.2)) := by
    funext x
    calc
      ‖q‖^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2)
          = ‖q‖^(1 + (6*x.1*x.1+4*x.1) + (6*x.2*x.2+4*x.2)) := by congr 1; ring
      _ = ‖q‖^(1 + (6*x.1*x.1+4*x.1)) * ‖q‖^(6*x.2*x.2+4*x.2) := by
          rw [← zpow_add_of_nonneg_real (a := 1 + (6*x.1*x.1+4*x.1))
            (b := 6*x.2*x.2+4*x.2)
            (by nlinarith [six_n_sq_add_four_n_nonneg x.1]) (six_n_sq_add_four_n_nonneg x.2)]
      _ = (‖q‖^(1:ℤ) * ‖q‖^(6*x.1*x.1+4*x.1)) * ‖q‖^(6*x.2*x.2+4*x.2) := by
          rw [← zpow_add_of_nonneg_real (a := (1:ℤ)) (b := 6*x.1*x.1+4*x.1)
            (by norm_num) (six_n_sq_add_four_n_nonneg x.1)]
      _ = ‖q‖ * (‖q‖^(6*x.1*x.1+4*x.1) * ‖q‖^(6*x.2*x.2+4*x.2)) := by
          rw [zpow_one]; ring
  rw [hprod]
  have hprod2 : Summable (fun x : ℤ×ℤ =>
      ‖q‖^(6*x.1*x.1+4*x.1) * ‖q‖^(6*x.2*x.2+4*x.2)) := by
    rw [summable_prod_of_nonneg (fun x =>
      mul_nonneg (zpow_nonneg (norm_nonneg q) _) (zpow_nonneg (norm_nonneg q) _))]
    constructor
    · intro x
      exact hf.mul_left (‖q‖^(6*x*x+4*x))
    · have h : (fun x : ℤ => ∑' y : ℤ,
          ‖q‖^(6*x*x+4*x) * ‖q‖^(6*y*y+4*y)) =
          fun x : ℤ => ‖q‖^(6*x*x+4*x) * (∑' y : ℤ, ‖q‖^(6*y*y+4*y)) := by
        funext x
        rw [tsum_mul_left]
      rw [h]
      exact hf.mul_right _
  exact hprod2.mul_left ‖q‖

/-- Summability of an indicator of a parity condition times the reindexed majorant. -/
lemma summable_indicator_gauss' (q : ℂ) (hq1 : ‖q‖ < 1) (P : ℤ×ℤ → Prop)
    [DecidablePred P] :
    Summable (fun x : ℤ×ℤ =>
      if P x then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0) := by
  apply Summable.of_norm_bounded (summable_gauss_prod' q hq1)
  intro x
  by_cases hP : P x
  · simp [hP, norm_zpow]
  · simp [hP, zpow_nonneg (norm_nonneg q) _]

/-- Double-sum form of `q * cubicT(q^2)^2`. -/
lemma q_mul_T_sq_eq_double (q : ℂ) (hq1 : ‖q‖ < 1) :
    q * cubicT (q^2)^2 = ∑' x : ℤ×ℤ,
      (-1:ℂ)^(x.1+x.2) * q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hT : Summable (fun n : ℤ => (-1:ℂ)^n * (q^2)^(3*n*n+2*n)) :=
    summable_T (q^2) hq2
  have hprod : Summable (fun x : ℤ×ℤ =>
      ((-1:ℂ)^x.1 * (q^2)^(3*x.1*x.1+2*x.1)) *
      ((-1:ℂ)^x.2 * (q^2)^(3*x.2*x.2+2*x.2))) :=
    summable_prod_of_summable_norm
      (fun n => (-1:ℂ)^n * (q^2)^(3*n*n+2*n))
      (fun n => (-1:ℂ)^n * (q^2)^(3*n*n+2*n)) hT.norm hT.norm
  have hsq : cubicT (q^2)^2 = ∑' x : ℤ×ℤ,
      ((-1:ℂ)^x.1 * (q^2)^(3*x.1*x.1+2*x.1)) *
      ((-1:ℂ)^x.2 * (q^2)^(3*x.2*x.2+2*x.2)) := by
    unfold cubicT
    simpa only [pow_two] using (Summable.tsum_mul_tsum
      (f := fun n : ℤ => (-1:ℂ)^n * (q^2)^(3*n*n+2*n))
      (g := fun n : ℤ => (-1:ℂ)^n * (q^2)^(3*n*n+2*n)) hT hT hprod)
  rw [hsq]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  have hq2pow (n : ℤ) : (q^2)^(3*n*n+2*n) = q^(6*n*n+4*n) := by
    have h : (q^2 : ℂ) = q^(2:ℤ) := (zpow_natCast q 2).symm
    rw [h, ← zpow_mul]
    congr 1
    ring
  rw [hq2pow x.1, hq2pow x.2]
  have hsign : (-1:ℂ)^x.1 * (-1:ℂ)^x.2 = (-1:ℂ)^(x.1+x.2) := by
    rw [← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0)]
  have hq1' : q^(6*x.1*x.1+4*x.1) * q^(6*x.2*x.2+4*x.2) =
      q^(6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) := by
    rw [show (6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2 : ℤ) =
        (6*x.1*x.1+4*x.1) + (6*x.2*x.2+4*x.2) by ring]
    exact zpow_add_of_nonneg_complex (six_n_sq_add_four_n_nonneg x.1) (six_n_sq_add_four_n_nonneg x.2)
  have hq2' : q * q^(6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) =
      q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) := by
    have hsum : (0:ℤ) ≤ (6*x.1*x.1+4*x.1) + (6*x.2*x.2+4*x.2) :=
      add_nonneg (six_n_sq_add_four_n_nonneg x.1) (six_n_sq_add_four_n_nonneg x.2)
    have hsum' : (0:ℤ) ≤ 6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2 := by
      convert hsum using 1; ring
    calc
      q * q^(6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2)
          = q^(1:ℤ) * q^(6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) := by rw [zpow_one]
      _ = q^(1 + (6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2)) :=
          zpow_add_of_nonneg_complex (by norm_num) hsum'
      _ = q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) := by congr 1; ring
  calc
    q * (((-1:ℂ)^x.1 * q^(6*x.1*x.1+4*x.1)) * ((-1:ℂ)^x.2 * q^(6*x.2*x.2+4*x.2)))
        = (q * (q^(6*x.1*x.1+4*x.1) * q^(6*x.2*x.2+4*x.2))) *
            ((-1:ℂ)^x.1 * (-1:ℂ)^x.2) := by ring
    _ = q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) * (-1:ℂ)^(x.1+x.2) := by
        rw [hq1', hq2', hsign]
    _ = (-1:ℂ)^(x.1+x.2) * q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) := by ring

/-- Lemma 69: the cubic theta addition identity. -/
theorem theta_addition_for_cubic_H (q : ℂ) (hq1 : ‖q‖ < 1) :
    cubicT q * Phi (-q) - cubicT (-q) * Phi q + 2*q*cubicT (q^2)^2 = 0 := by
  have hEven : Summable (fun x : ℤ×ℤ =>
      if Even (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0) :=
    summable_indicator_gauss' q hq1 _
  have hOdd : Summable (fun x : ℤ×ℤ =>
      if Odd (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0) :=
    summable_indicator_gauss' q hq1 _
  have hpoint : ∀ x : ℤ×ℤ,
      (-1:ℂ)^(x.1+x.2) * q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2)
      = (if Even (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0)
        - (if Odd (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0) := by
    intro x
    rcases Int.even_or_odd (x.1+x.2) with h | h
    · have hno : ¬ Odd (x.1+x.2) := Int.not_odd_iff_even.mpr h
      simp only [h, hno, if_true, if_false, sub_zero]
      rw [h.neg_one_zpow, one_mul]
    · have hne : ¬ Even (x.1+x.2) := Int.not_even_iff_odd.mpr h
      simp only [h, hne, if_true, if_false, sub_zero]
      rw [h.neg_one_zpow]
      ring
  have hsplit : (∑' x : ℤ×ℤ,
        (-1:ℂ)^(x.1+x.2) * q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2))
      = (∑' x : ℤ×ℤ,
          if Even (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0)
        - (∑' x : ℤ×ℤ,
          if Odd (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0) := by
    rw [show (∑' x : ℤ×ℤ,
        (-1:ℂ)^(x.1+x.2) * q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2))
        = ∑' x : ℤ×ℤ,
          ((if Even (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0)
            - (if Odd (x.1+x.2) then q^(1+6*x.1*x.1+4*x.1+6*x.2*x.2+4*x.2) else 0)) from
      tsum_congr hpoint]
    exact (hEven.hasSum.sub hOdd.hasSum).tsum_eq
  rw [theta_difference_parity_split q hq1]
  rw [S_odd_reindex q, S_even_reindex q]
  rw [show 2 * q * cubicT (q^2)^2 = 2 * (q * cubicT (q^2)^2) by ring]
  rw [q_mul_T_sq_eq_double q hq1]
  rw [hsplit]
  ring

/-- `Phi q ≠ 0` for `q ≠ 0` and `‖q‖ < 1`. -/
lemma Phi_ne_zero (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < 1) : Phi q ≠ 0 := by
  have hq6 : ‖q^6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
  have hD : RNotes.qPochhammerInfinity (q^3) (q^6) ≠ 0 := by
    apply RNotes.qPochhammerInfinity_ne_zero
    · exact hq6
    · intro n
      rw [RNotes.qPochhammerFactor]
      have h : q^3 * (q^6)^n = q^(6*n+3) := by
        rw [show (q^6)^n = q^(6*n) by rw [← pow_mul]]
        rw [← pow_add]; congr 1; ring
      rw [h]
      exact one_sub_pow_ne_zero q hq1 (6*n+3) (by omega)
  have hP : RNotes.qPochhammerInfinity (q^6) (q^6) ≠ 0 := (qPoch_inf_ne_zero (q^6) hq6).1
  have hPhi : Phi q = RNotes.qPochhammerInfinity (q^3) (q^6)^2 *
      RNotes.qPochhammerInfinity (q^6) (q^6) := by
    have h := S0_bilateral_JTP q hq hq1
    unfold Phi
    rw [h]
    ring
  rw [hPhi]
  exact mul_ne_zero (pow_ne_zero 2 hD) hP

/-- Lemma 70: the two-dissection identity for `H`. -/
theorem H_two_dissection (q : ℂ) (hq1 : ‖q‖ < 1) :
    H q - H (-q) + 2*q*H (q^2)^2 = 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [H, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  · have hq2 : ‖q^2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq1 (by norm_num)
    have hqneg : ‖-q‖ < 1 := by simpa using hq1
    have hHq := H_eq_T_div_Phi q hq0 hq1
    have hHneg := H_eq_T_div_Phi (-q) (neg_ne_zero.mpr hq0) hqneg
    have hHq2 := H_eq_T_div_Phi (q^2) (pow_ne_zero 2 hq0) hq2
    have hPq := Phi_ne_zero q hq0 hq1
    have hPneg := Phi_ne_zero (-q) (neg_ne_zero.mpr hq0) hqneg
    have hPq2 := Phi_ne_zero (q^2) (pow_ne_zero 2 hq0) hq2
    have hPmul := Phi_mul_Phi_neg q hq0 hq1
    have hkey := theta_addition_for_cubic_H q hq1
    rw [hHq, hHneg, hHq2]
    field_simp [hPq, hPneg, hPq2]
    linear_combination (Phi (q^2)^2) * hkey + (2*q*cubicT (q^2)^2) * hPmul

/-- The product formula `ch03Cubic r = r * H (r^3)`. -/
lemma ch03Cubic_eq (r : ℂ) (hr : ‖r‖ < 1) :
    ch03Cubic r = r * H (r^3) := by
  have h := (entry_3_3_1_a r hr).2.2.2.2
  unfold H
  have e1 : (r^3)^2 = r^6 := by ring
  have e2 : (r^3)^3 = r^9 := by ring
  have e3 : (r^3)^6 = r^18 := by ring
  rw [e1, e2, e3]
  rw [h]
  simp only [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  ring

/-- Lemma 71: the cubic sign relation. -/
theorem cubic_sign_relation (r : ℂ) (hr : ‖r‖ < 1) :
    ch03Cubic r + ch03Cubic (-r) + 2*(ch03Cubic r)^2*(ch03Cubic (-r))^2 = 0 := by
  have hr3 : ‖r^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hCr := ch03Cubic_eq r hr
  have hCnr : ch03Cubic (-r) = -r * H (-(r^3)) := by
    have h := ch03Cubic_eq (-r) (by simpa using hr)
    rw [h]
    have e : (-r)^3 = -(r^3) := by ring
    rw [e]
  have hH70 := H_two_dissection (r^3) hr3
  have hH62 := H_mul_H_neg (r^3) hr3
  rw [hCr, hCnr]
  linear_combination r * hH70 + (2*r^4*(H (r^3)*H (-(r^3)) + H ((r^3)^2))) * hH62

/-- Lemma 72: the cubic product relation. -/
theorem cubic_product_relation (r : ℂ) (hr : ‖r‖ < 1) :
    -ch03Cubic r * ch03Cubic (-r) = ch03Cubic (r^2) := by
  have hr2 : ‖r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hr3 : ‖r^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hCr := ch03Cubic_eq r hr
  have hCnr : ch03Cubic (-r) = -r * H (-(r^3)) := by
    have h := ch03Cubic_eq (-r) (by simpa using hr)
    rw [h]
    have e : (-r)^3 = -(r^3) := by ring
    rw [e]
  have hCr2 := ch03Cubic_eq (r^2) hr2
  have hH62 := H_mul_H_neg (r^3) hr3
  rw [hCr, hCnr, hCr2]
  have e : (r^2)^3 = (r^3)^2 := by ring
  rw [e]
  rw [← hH62]
  ring

/-- Lemma 73: Entry 3.3.4. -/
theorem entry_3_3_4 (r : ℂ) (hr : ‖r‖ < 1) :
    (ch03Cubic r)^2 + 2*(ch03Cubic (r^2))^2*ch03Cubic r - ch03Cubic (r^2) = 0 := by
  have h71 := cubic_sign_relation r hr
  have h72 := cubic_product_relation r hr
  have h72' : (ch03Cubic r)^2 * (ch03Cubic (-r))^2 = (ch03Cubic (r^2))^2 := by
    have h := congrArg (fun x : ℂ => x^2) h72
    rw [show (-ch03Cubic r * ch03Cubic (-r))^2 =
        (ch03Cubic r)^2 * (ch03Cubic (-r))^2 by ring] at h
    exact h
  linear_combination ch03Cubic r * h71 - (2*ch03Cubic r) * h72' + h72

end
end RamanujanLostNotebook.PartI


