-- Prove2me | Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
-- name    : RNotes_P2M_PartI_entry_1_4_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:47:13.057436+00:00
-- url     : https://prove2.me/theorems/1b0bd214-39a4-5b62-97fc-c7b8b201d907
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_4_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_4_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_4_1_aux of the rnote repository at 91815bf1.

import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_07.hex_f3.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch
import Definitions.hex_90.hex_18.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtR
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_0b.hex_c8.Def_RNotes_P2M_PartI_lemma_1_2_4_p01_aux
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_70.hex_0e.Def_RNotes_PartI_Chapter01_Probe_split
import Definitions.hex_64.hex_89.Def_RNotes_Foundation_RamanujanThetaDissection
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI
open Filter Topology RNotes
open scoped BigOperators

noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
noncomputable def alpha : ℂ := ((1 - Real.sqrt 5) / 2 : ℝ)
noncomputable def beta : ℂ := ((1 + Real.sqrt 5) / 2 : ℝ)

lemma zeta_primitive : IsPrimitiveRoot zeta 5 := by
  simpa [zeta] using Complex.isPrimitiveRoot_exp 5 (by decide)

lemma zeta_sum_14 : zeta + zeta^4 = -alpha := by
  have htheta : zeta = Complex.exp (((2*Real.pi/5 : ℝ) : ℂ) * Complex.I) := by
    rw [zeta]; push_cast; ring
  have h4 : zeta^4 = Complex.exp (((8*Real.pi/5 : ℝ) : ℂ) * Complex.I) := by
    rw [htheta, ← Complex.exp_nat_mul (x := ((2*Real.pi/5 : ℝ) : ℂ) * Complex.I) 4]
    congr 1; push_cast; ring
  rw [h4, htheta, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.neg_re, alpha]
    rw [show (8:ℝ)*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 by ring,
        Real.cos_two_pi_sub]
    have hcos : Real.cos (2*Real.pi/5) = (Real.sqrt 5 - 1)/4 := by
      rw [show 2*Real.pi/5 = 2*(Real.pi/5) by ring, Real.cos_two_mul,
          Real.cos_pi_div_five]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
    rw [hcos]; ring
  · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.neg_im, alpha]
    rw [show (8:ℝ)*Real.pi/5 = 2*Real.pi - 2*Real.pi/5 by ring,
        Real.sin_two_pi_sub]
    ring

lemma zeta_sum_23 : zeta^2 + zeta^3 = -beta := by
  have htheta : zeta = Complex.exp (((2*Real.pi/5 : ℝ) : ℂ) * Complex.I) := by
    rw [zeta]; push_cast; ring
  have h2 : zeta^2 = Complex.exp (((4*Real.pi/5 : ℝ) : ℂ) * Complex.I) := by
    rw [htheta, ← Complex.exp_nat_mul (x := ((2*Real.pi/5 : ℝ) : ℂ) * Complex.I) 2]
    congr 1; push_cast; ring
  have h3 : zeta^3 = Complex.exp (((6*Real.pi/5 : ℝ) : ℂ) * Complex.I) := by
    rw [htheta, ← Complex.exp_nat_mul (x := ((2*Real.pi/5 : ℝ) : ℂ) * Complex.I) 3]
    congr 1; push_cast; ring
  rw [h2, h3, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.neg_re, beta]
    rw [show (4:ℝ)*Real.pi/5 = Real.pi - Real.pi/5 by ring, Real.cos_pi_sub,
        show (6:ℝ)*Real.pi/5 = Real.pi + Real.pi/5 by ring,
        show Real.pi + Real.pi/5 = Real.pi/5 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_five]
    ring
  · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.neg_im, beta]
    rw [show (4:ℝ)*Real.pi/5 = Real.pi - Real.pi/5 by ring, Real.sin_pi_sub,
        show (6:ℝ)*Real.pi/5 = Real.pi + Real.pi/5 by ring,
        show Real.pi + Real.pi/5 = Real.pi/5 + Real.pi by ring, Real.sin_add_pi]
    ring

lemma quadratic_alpha (y : ℂ) : 1 + alpha*y + y^2 = (1-zeta*y)*(1-zeta^4*y) := by
  have h1 : zeta^5 = 1 := zeta_primitive.pow_eq_one
  have hz : zeta * zeta^4 = 1 := by
    rw [← pow_succ', show 4+1 = 5 by norm_num, h1]
  rw [show (1-zeta*y)*(1-zeta^4*y) = 1 - (zeta + zeta^4)*y + (zeta*zeta^4)*y^2 by ring]
  rw [hz, zeta_sum_14]; ring

lemma quadratic_beta (y : ℂ) : 1 + beta*y + y^2 = (1-zeta^2*y)*(1-zeta^3*y) := by
  have h1 : zeta^5 = 1 := zeta_primitive.pow_eq_one
  have hz : zeta^2 * zeta^3 = 1 := by
    rw [← pow_add]; norm_num [h1]
  rw [show (1-zeta^2*y)*(1-zeta^3*y) = 1 - (zeta^2 + zeta^3)*y + (zeta^2*zeta^3)*y^2 by ring]
  rw [hz, zeta_sum_23]; ring

lemma Qb_eq (z : ℂ) (hz : ‖z‖ < 1) :
    ch1QuadraticProduct z beta 1 1 =
      qPochhammerInfinity (zeta^2 * z) z * qPochhammerInfinity (zeta^3 * z) z := by
  have hfac2 : Multipliable (fun k : ℕ => 1 - zeta^2 * z^(1+k)) := by
    refine (qPochhammer_converges (zeta^2 * z) z hz).multipliable.congr ?_
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hfac3 : Multipliable (fun k : ℕ => 1 - zeta^3 * z^(1+k)) := by
    refine (qPochhammer_converges (zeta^3 * z) z hz).multipliable.congr ?_
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hpoch2 : qPochhammerInfinity (zeta^2 * z) z = ∏' k : ℕ, (1 - zeta^2 * z^(1+k)) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hpoch3 : qPochhammerInfinity (zeta^3 * z) z = ∏' k : ℕ, (1 - zeta^3 * z^(1+k)) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  rw [ch1QuadraticProduct, hpoch2, hpoch3]
  calc
    (∏' k : ℕ, (1 + beta * z ^ (1 + 1*k) + z ^ (2 * (1 + 1*k))))
        = ∏' k : ℕ, ((1 - zeta^2 * z^(1+k)) * (1 - zeta^3 * z^(1+k))) := by
          apply tprod_congr
          intro k
          have h := quadratic_beta (z^(1+k))
          rw [show 1 + 1*k = 1 + k by ring,
              show z ^ (2 * (1 + k)) = (z^(1+k))^2 by
                rw [show 2*(1+k) = (1+k)*2 by ring, pow_mul]]
          exact h
    _ = (∏' k : ℕ, (1 - zeta^2 * z^(1+k))) * ∏' k : ℕ, (1 - zeta^3 * z^(1+k)) :=
          hfac2.tprod_mul hfac3

lemma Qa_eq (z : ℂ) (hz : ‖z‖ < 1) :
    ch1QuadraticProduct z alpha 1 1 =
      qPochhammerInfinity (zeta * z) z * qPochhammerInfinity (zeta^4 * z) z := by
  have hfac1 : Multipliable (fun k : ℕ => 1 - zeta * z^(1+k)) := by
    refine (qPochhammer_converges (zeta * z) z hz).multipliable.congr ?_
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hfac4 : Multipliable (fun k : ℕ => 1 - zeta^4 * z^(1+k)) := by
    refine (qPochhammer_converges (zeta^4 * z) z hz).multipliable.congr ?_
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hpoch1 : qPochhammerInfinity (zeta * z) z = ∏' k : ℕ, (1 - zeta * z^(1+k)) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hpoch4 : qPochhammerInfinity (zeta^4 * z) z = ∏' k : ℕ, (1 - zeta^4 * z^(1+k)) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  rw [ch1QuadraticProduct, hpoch1, hpoch4]
  calc
    (∏' k : ℕ, (1 + alpha * z ^ (1 + 1*k) + z ^ (2 * (1 + 1*k))))
        = ∏' k : ℕ, ((1 - zeta * z^(1+k)) * (1 - zeta^4 * z^(1+k))) := by
          apply tprod_congr
          intro k
          have h := quadratic_alpha (z^(1+k))
          rw [show 1 + 1*k = 1 + k by ring,
              show z ^ (2 * (1 + k)) = (z^(1+k))^2 by
                rw [show 2*(1+k) = (1+k)*2 by ring, pow_mul]]
          exact h
    _ = (∏' k : ℕ, (1 - zeta * z^(1+k))) * ∏' k : ℕ, (1 - zeta^4 * z^(1+k)) :=
          hfac1.tprod_mul hfac4

lemma E_Qa_Qb (z : ℂ) (hz : ‖z‖ < 1) :
    eulerFunction z * ch1QuadraticProduct z alpha 1 1 * ch1QuadraticProduct z beta 1 1 =
      eulerFunction (z^5) := by
  rw [Qa_eq z hz, Qb_eq z hz, eulerFunction, eulerFunction]
  have h := RNotes.P2M.PartI.Lemma124.qpoch_p_orbit zeta z z 5 (by norm_num) zeta_primitive hz
  rw [← h]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ]
  simp
  ring

lemma zeta_pow_mod_five (k : ℕ) : zeta^k = zeta^(k % 5) := by
  have h1 : zeta^5 = 1 := zeta_primitive.pow_eq_one
  have hk : k = 5 * (k / 5) + k % 5 := by omega
  conv_lhs => rw [hk]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

lemma zeta_pow_eq_one_of_dvd {k : ℕ} (h : 5 ∣ k) : zeta^k = 1 := by
  rw [zeta_pow_mod_five k, Nat.mod_eq_zero_of_dvd h, pow_zero]

lemma Tterm_eq (x : ℂ) (m : ℤ) :
    Entry_1_2_2_Probe.Tterm (zeta^4 * x) (zeta^2) m =
      ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) m := by
  simp only [Entry_1_2_2_Probe.Tterm]
  have hz8 : zeta^8 = zeta^3 := by
    have h := zeta_pow_mod_five 8
    norm_num at h
    exact h
  rw [show -((zeta^4 * x) * (zeta^2)^2) = -zeta^3 * x by
    rw [show (zeta^4 * x) * (zeta^2)^2 = zeta^8 * x by ring, hz8]
    ring]

lemma Tterm_summable (x : ℂ) (hx : ‖x‖ < 1) :
    Summable (Entry_1_2_2_Probe.Tterm (zeta^4 * x) (zeta^2)) := by
  have hprod : (-zeta^2) * (-zeta^3 * x) = x := by
    rw [show (-zeta^2) * (-zeta^3 * x) = zeta^5 * x by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have hab : ‖(-zeta^2) * (-zeta^3 * x)‖ < 1 := by rw [hprod]; exact hx
  exact (thetaSummable_of_norm_mul_lt_one (-zeta^2) (-zeta^3 * x) hab).congr
    (fun n => (Tterm_eq x n).symm)

lemma qPochhammerInfinity_mul_q (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q = (1 - a) * qPochhammerInfinity (a * q) q := by
  rw [qPochhammerInfinity_eq_finite_mul_shift a q hq 1]
  simp

lemma zeta_rel : zeta^4 - zeta^3 = -alpha * (1 - zeta^2) := by
  have hz1 : zeta ≠ 1 := zeta_primitive.ne_one (by norm_num)
  have hsum5 : 1 + zeta + zeta^2 + zeta^3 + zeta^4 = 0 := by
    have hmul : (zeta - 1) * (1 + zeta + zeta^2 + zeta^3 + zeta^4) = 0 := by
      rw [show (zeta - 1) * (1 + zeta + zeta^2 + zeta^3 + zeta^4) = zeta^5 - 1 by ring,
        zeta_primitive.pow_eq_one]
      ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz1)
  have hz3 : zeta^3 = -(1 + zeta + zeta^2 + zeta^4) := by
    linear_combination hsum5
  have hz3' : zeta^3 = alpha * (1 + zeta) := by
    have hα : alpha = -(zeta + zeta^4) := by rw [zeta_sum_14]; ring
    rw [hα]
    rw [show -(zeta + zeta^4) * (1 + zeta) = -(1 + zeta + zeta^2 + zeta^4) by
      rw [show -(zeta + zeta^4) * (1 + zeta) = -(zeta^5 + zeta + zeta^2 + zeta^4) by ring]
      rw [zeta_primitive.pow_eq_one]]
    exact hz3
  calc
    zeta^4 - zeta^3 = -zeta^3 * (1 - zeta) := by ring
    _ = -(alpha * (1 + zeta)) * (1 - zeta) := by rw [hz3']
    _ = -alpha * (1 - zeta^2) := by ring

/-- The five residue-class sums for the theta series `f(-ζ²,-ζ³x)`, with
`q = x^5`. -/
lemma class_sum_zero (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 0)) =
      ramanujanTheta (-(x^5)^2) (-(x^5)^3) := by
  have hA : (zeta^4*x)^10 * (zeta^2)^35 = (x^5)^2 := by
    have hz : zeta^110 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^10 * (zeta^2)^35 = zeta^110 * x^10 := by ring
      _ = x^10 := by rw [hz, one_mul]
      _ = (x^5)^2 := by ring
  have hB : (zeta^4*x)^15 * (zeta^2)^40 = (x^5)^3 := by
    have hz : zeta^140 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^15 * (zeta^2)^40 = zeta^140 * x^15 := by ring
      _ = x^15 := by rw [hz, one_mul]
      _ = (x^5)^3 := by ring
  rw [show (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 0))
      = ∑' n : ℤ, Entry_1_2_2_Probe.Tterm (zeta^4*x) (zeta^2) (5*n + 0) from
    tsum_congr (fun n => (Tterm_eq x (5*n + 0)).symm)]
  rw [Entry_1_2_2_Probe.class0_sum (zeta^4*x) (zeta^2) (Tterm_summable x hx), hA, hB]

lemma class_sum_one (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 1)) =
      -zeta^2 * ramanujanTheta (-(x^5)^3) (-(x^5)^2) := by
  have hA : (zeta^4*x)^15 * (zeta^2)^50 = (x^5)^3 := by
    have hz : zeta^160 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^15 * (zeta^2)^50 = zeta^160 * x^15 := by ring
      _ = x^15 := by rw [hz, one_mul]
      _ = (x^5)^3 := by ring
  have hB : (zeta^4*x)^10 * (zeta^2)^25 = (x^5)^2 := by
    have hz : zeta^90 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^10 * (zeta^2)^25 = zeta^90 * x^10 := by ring
      _ = x^10 := by rw [hz, one_mul]
      _ = (x^5)^2 := by ring
  rw [show (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 1))
      = ∑' n : ℤ, Entry_1_2_2_Probe.Tterm (zeta^4*x) (zeta^2) (5*n + 1) from
    tsum_congr (fun n => (Tterm_eq x (5*n + 1)).symm)]
  rw [Entry_1_2_2_Probe.class1_sum (zeta^4*x) (zeta^2) (Tterm_summable x hx), hA, hB]

lemma class_sum_two (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 2)) =
      zeta^4 * x * ramanujanTheta (-(x^5)^4) (-(x^5)) := by
  have hA : (zeta^4*x)^20 * (zeta^2)^65 = (x^5)^4 := by
    have hz : zeta^210 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^20 * (zeta^2)^65 = zeta^210 * x^20 := by ring
      _ = x^20 := by rw [hz, one_mul]
      _ = (x^5)^4 := by ring
  have hB : (zeta^4*x)^5 * (zeta^2)^10 = (x^5) := by
    have hz : zeta^40 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^5 * (zeta^2)^10 = zeta^40 * x^5 := by ring
      _ = x^5 := by rw [hz, one_mul]
  have hC : (zeta^4*x) * (zeta^2)^5 = zeta^4 * x := by
    have hz : zeta^14 = zeta^4 := by
      have h := zeta_pow_mod_five 14
      norm_num at h
      exact h
    calc
      (zeta^4*x) * (zeta^2)^5 = zeta^14 * x := by ring
      _ = zeta^4 * x := by rw [hz]
  rw [show (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 2))
      = ∑' n : ℤ, Entry_1_2_2_Probe.Tterm (zeta^4*x) (zeta^2) (5*n + 2) from
    tsum_congr (fun n => (Tterm_eq x (5*n + 2)).symm)]
  rw [Entry_1_2_2_Probe.class2_sum (zeta^4*x) (zeta^2) (Tterm_summable x hx), hA, hB, hC]

lemma class_sum_three (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 3)) = 0 := by
  have hA : (zeta^4*x)^3 * (zeta^2)^7 = zeta * x^3 := by
    have hz : zeta^26 = zeta := by
      have h := zeta_pow_mod_five 26
      norm_num at h
      exact h
    calc
      (zeta^4*x)^3 * (zeta^2)^7 = zeta^26 * x^3 := by ring
      _ = zeta * x^3 := by rw [hz]
  have hB : (zeta^2)^5 = 1 := by
    have hz : zeta^10 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^2)^5 = zeta^10 := by ring
      _ = 1 := by rw [hz]
  have hC : (zeta^4*x)^25 * (zeta^2)^70 = (x^5)^5 := by
    have hz : zeta^240 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^25 * (zeta^2)^70 = zeta^240 * x^25 := by ring
      _ = x^25 := by rw [hz, one_mul]
      _ = (x^5)^5 := by ring
  rw [show (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 3))
      = ∑' n : ℤ, Entry_1_2_2_Probe.Tterm (zeta^4*x) (zeta^2) (5*n + 3) from
    tsum_congr (fun n => (Tterm_eq x (5*n + 3)).symm)]
  rw [Entry_1_2_2_Probe.class3_sum (zeta^4*x) (zeta^2) (Tterm_summable x hx), hA, hB, hC]
  have hx25 : ‖(x^5)^5‖ < 1 := by
    rw [norm_pow, norm_pow, ← pow_mul]
    exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  rw [ramanujanTheta_neg_one (-((x^5)^5)) (by simpa [norm_neg] using hx25)]
  ring

lemma class_sum_four (x : ℂ) (hx : ‖x‖ < 1) :
    (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 4)) =
      -zeta^3 * x * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
  have hA : (zeta^4*x)^5 * (zeta^2)^20 = (x^5) := by
    have hz : zeta^60 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^5 * (zeta^2)^20 = zeta^60 * x^5 := by ring
      _ = x^5 := by rw [hz, one_mul]
  have hB : (zeta^4*x)^20 * (zeta^2)^55 = (x^5)^4 := by
    have hz : zeta^190 = 1 := zeta_pow_eq_one_of_dvd (by norm_num)
    calc
      (zeta^4*x)^20 * (zeta^2)^55 = zeta^190 * x^20 := by ring
      _ = x^20 := by rw [hz, one_mul]
      _ = (x^5)^4 := by ring
  have hC : (zeta^4*x) * (zeta^2)^2 = zeta^3 * x := by
    have hz : zeta^8 = zeta^3 := by
      have h := zeta_pow_mod_five 8
      norm_num at h
      exact h
    calc
      (zeta^4*x) * (zeta^2)^2 = zeta^8 * x := by ring
      _ = zeta^3 * x := by rw [hz]
  rw [show (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 4))
      = ∑' n : ℤ, Entry_1_2_2_Probe.Tterm (zeta^4*x) (zeta^2) (5*n + 4) from
    tsum_congr (fun n => (Tterm_eq x (5*n + 4)).symm)]
  rw [Entry_1_2_2_Probe.class4_sum (zeta^4*x) (zeta^2) (Tterm_summable x hx), hA, hB, hC]
  ring

theorem theta_dissection_alpha_prod (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ramanujanTheta (-zeta^2) (-zeta^3 * x) =
      (1 - zeta^2) * (ch1QuadraticProduct x beta 1 1 * eulerFunction x) := by
  have hz0 : zeta ≠ 0 := by
    intro h
    have hpow := zeta_primitive.pow_eq_one
    rw [h] at hpow
    norm_num at hpow
  have hprodz : (-zeta^2) * (-zeta^3 * x) = x := by
    rw [show (-zeta^2) * (-zeta^3 * x) = zeta^5 * x by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have ha : -zeta^2 ≠ 0 := by
    rw [neg_ne_zero]
    exact pow_ne_zero 2 hz0
  have hb : -zeta^3 * x ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hz0)) hx0
  have hab : ‖(-zeta^2) * (-zeta^3 * x)‖ < 1 := by rw [hprodz]; exact hx
  have hθ := ramanujanTheta_eq_thetaProduct (-zeta^2) (-zeta^3 * x) ha hb hab
  rw [hθ, ramanujanThetaProduct]
  simp only [neg_neg]
  rw [hprodz]
  rw [qPochhammerInfinity_mul_q (zeta^2) x hx]
  rw [Qb_eq x hx]
  simp only [eulerFunction]
  ring

/-- Step A: the golden-ratio theta dissection. -/
theorem theta_dissection_alpha (t : ℂ) (ht : t.re < 0) :
    ramanujanTheta (-((Complex.exp t)^2)) (-((Complex.exp t)^3)) -
      alpha * Complex.exp (t/5) * ramanujanTheta (-(Complex.exp t)) (-((Complex.exp t)^4)) =
    ch1QuadraticProduct (Complex.exp (t/5)) beta 1 1 * eulerFunction (Complex.exp (t/5)) := by
  set x : ℂ := Complex.exp (t/5) with hxdef
  have hx : ‖x‖ < 1 := by
    rw [hxdef, Complex.norm_exp, Real.exp_lt_one_iff]
    simp
    linarith
  have hq : x^5 = Complex.exp t := by
    rw [hxdef, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hz0 : zeta ≠ 0 := by
    intro h
    have hpow := zeta_primitive.pow_eq_one
    rw [h] at hpow
    norm_num at hpow
  have hx0 : x ≠ 0 := by
    rw [hxdef]
    exact Complex.exp_ne_zero _
  have hprodz : (-zeta^2) * (-zeta^3 * x) = x := by
    rw [show (-zeta^2) * (-zeta^3 * x) = zeta^5 * x by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have hsum : Summable (ramanujanThetaTerm (-zeta^2) (-zeta^3 * x)) := by
    have hab : ‖(-zeta^2) * (-zeta^3 * x)‖ < 1 := by rw [hprodz]; exact hx
    exact thetaSummable_of_norm_mul_lt_one (-zeta^2) (-zeta^3 * x) hab
  have hmaster : ramanujanTheta (-zeta^2) (-zeta^3 * x) =
      (1 - zeta^2) * ramanujanTheta (-(x^5)^2) (-(x^5)^3) +
        (zeta^4 - zeta^3) * x * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
    rw [ramanujanTheta]
    calc
      (∑' m : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) m)
          = (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 0)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 1)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 2)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 3)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 4)) :=
            tsum_split_mod5 (ramanujanThetaTerm (-zeta^2) (-zeta^3 * x)) hsum
      _ = (1 - zeta^2) * ramanujanTheta (-(x^5)^2) (-(x^5)^3) +
            (zeta^4 - zeta^3) * x * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
            have hs1 : ramanujanTheta (-(x^5)^3) (-(x^5)^2) =
                ramanujanTheta (-(x^5)^2) (-(x^5)^3) :=
              Entry_1_2_2_Probe.ramanujanTheta_swap _ _
            have hs2 : ramanujanTheta (-(x^5)^4) (-(x^5)) =
                ramanujanTheta (-(x^5)) (-(x^5)^4) :=
              Entry_1_2_2_Probe.ramanujanTheta_swap _ _
            rw [class_sum_zero x hx, class_sum_one x hx, class_sum_two x hx,
                class_sum_three x hx, class_sum_four x hx, hs1, hs2]
            ring
  have hprod : ramanujanTheta (-zeta^2) (-zeta^3 * x) =
      (1 - zeta^2) * (ch1QuadraticProduct x beta 1 1 * eulerFunction x) :=
    theta_dissection_alpha_prod x hx hx0
  have hD : ramanujanTheta (-(x^5)^2) (-(x^5)^3) -
      alpha * x * ramanujanTheta (-(x^5)) (-(x^5)^4) =
      ch1QuadraticProduct x beta 1 1 * eulerFunction x := by
    have h1 : ramanujanTheta (-zeta^2) (-zeta^3 * x) =
        (1 - zeta^2) * (ramanujanTheta (-(x^5)^2) (-(x^5)^3) -
          alpha * x * ramanujanTheta (-(x^5)) (-(x^5)^4)) := by
      rw [hmaster, zeta_rel]
      ring
    have hne : (1 - zeta^2) ≠ 0 := by
      rw [sub_ne_zero]
      exact (zeta_primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm
    have h2 : (1 - zeta^2) * (ramanujanTheta (-(x^5)^2) (-(x^5)^3) -
          alpha * x * ramanujanTheta (-(x^5)) (-(x^5)^4)) =
        (1 - zeta^2) * (ch1QuadraticProduct x beta 1 1 * eulerFunction x) := by
      rw [← h1, hprod]
    exact mul_left_cancel₀ hne h2
  rw [← hq]
  exact hD

/-- Step A for a general base `x`: the master identity with the five residue
classes, minus the theta-product evaluation. -/
theorem theta_dissection_alpha_x (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ramanujanTheta (-(x^5)^2) (-(x^5)^3) - alpha * x * ramanujanTheta (-(x^5)) (-(x^5)^4) =
    ch1QuadraticProduct x beta 1 1 * eulerFunction x := by
  have hz0 : zeta ≠ 0 := by
    intro h
    have hpow := zeta_primitive.pow_eq_one
    rw [h] at hpow
    norm_num at hpow
  have hprodz : (-zeta^2) * (-zeta^3 * x) = x := by
    rw [show (-zeta^2) * (-zeta^3 * x) = zeta^5 * x by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have hsum : Summable (ramanujanThetaTerm (-zeta^2) (-zeta^3 * x)) := by
    have hab : ‖(-zeta^2) * (-zeta^3 * x)‖ < 1 := by rw [hprodz]; exact hx
    exact thetaSummable_of_norm_mul_lt_one (-zeta^2) (-zeta^3 * x) hab
  have hmaster : ramanujanTheta (-zeta^2) (-zeta^3 * x) =
      (1 - zeta^2) * ramanujanTheta (-(x^5)^2) (-(x^5)^3) +
        (zeta^4 - zeta^3) * x * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
    rw [ramanujanTheta]
    calc
      (∑' m : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) m)
          = (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 0)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 1)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 2)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 3)) +
            (∑' n : ℤ, ramanujanThetaTerm (-zeta^2) (-zeta^3 * x) (5*n + 4)) :=
            tsum_split_mod5 (ramanujanThetaTerm (-zeta^2) (-zeta^3 * x)) hsum
      _ = (1 - zeta^2) * ramanujanTheta (-(x^5)^2) (-(x^5)^3) +
            (zeta^4 - zeta^3) * x * ramanujanTheta (-(x^5)) (-(x^5)^4) := by
            have hs1 : ramanujanTheta (-(x^5)^3) (-(x^5)^2) =
                ramanujanTheta (-(x^5)^2) (-(x^5)^3) :=
              Entry_1_2_2_Probe.ramanujanTheta_swap _ _
            have hs2 : ramanujanTheta (-(x^5)^4) (-(x^5)) =
                ramanujanTheta (-(x^5)) (-(x^5)^4) :=
              Entry_1_2_2_Probe.ramanujanTheta_swap _ _
            rw [class_sum_zero x hx, class_sum_one x hx, class_sum_two x hx,
                class_sum_three x hx, class_sum_four x hx, hs1, hs2]
            ring
  have hprod : ramanujanTheta (-zeta^2) (-zeta^3 * x) =
      (1 - zeta^2) * (ch1QuadraticProduct x beta 1 1 * eulerFunction x) :=
    theta_dissection_alpha_prod x hx hx0
  have hne : (1 - zeta^2) ≠ 0 := by
    rw [sub_ne_zero]
    exact (zeta_primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)).symm
  have h1 : ramanujanTheta (-zeta^2) (-zeta^3 * x) =
      (1 - zeta^2) * (ramanujanTheta (-(x^5)^2) (-(x^5)^3) -
        alpha * x * ramanujanTheta (-(x^5)) (-(x^5)^4)) := by
    rw [hmaster, zeta_rel]
    ring
  have h2 : (1 - zeta^2) * (ramanujanTheta (-(x^5)^2) (-(x^5)^3) -
        alpha * x * ramanujanTheta (-(x^5)) (-(x^5)^4)) =
      (1 - zeta^2) * (ch1QuadraticProduct x beta 1 1 * eulerFunction x) := by
    rw [← h1, hprod]
  exact mul_left_cancel₀ hne h2

end RamanujanLostNotebook.PartI


