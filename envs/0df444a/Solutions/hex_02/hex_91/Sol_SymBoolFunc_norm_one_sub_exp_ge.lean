-- Prove2me | solution 1 for SymBoolFunc.norm_one_sub_exp_ge
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:12.095225+00:00
-- url     : https://prove2.me/submissions/f785e050-5c2e-4019-a98e-e1ea931641eb

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors

section

namespace SymBoolFunc

open Complex

open scoped Real

theorem sin_ge_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1.65) : x / 2 ≤ Real.sin x := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d4
  by_cases hx : x ≤ π / 2
  · have := Real.mul_le_sin h0 hx
    have h2 : x / 2 ≤ 2 / π * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  · push Not at hx
    have hs : Real.sin x = Real.sin (π - x) := (Real.sin_pi_sub x).symm
    have := Real.mul_le_sin (x := π - x) (by linarith) (by linarith)
    rw [hs]
    have h2 : x / 2 ≤ 2 / π * (π - x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith

theorem norm_one_sub_exp_sq (w : ℂ) :
    ‖1 - Complex.exp w‖ ^ 2 =
      (1 - Real.exp w.re) ^ 2 + 4 * Real.exp w.re * Real.sin (w.im / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.exp_re, Complex.sub_im, Complex.one_im,
    Complex.exp_im, zero_sub]
  have hc : Real.cos w.im = 1 - 2 * Real.sin (w.im / 2) ^ 2 := by
    rw [show w.im = 2 * (w.im / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    rw [show 2 * (w.im / 2) / 2 = w.im / 2 by ring]; ring
  have hs := Real.sin_sq_add_cos_sq w.im
  have he : Real.exp w.re ^ 2 = Real.exp w.re * Real.exp w.re := sq _
  rw [hc] at hs ⊢
  nlinarith [hs]

theorem exp_half_le : Real.exp (1 / 2) ≤ 1.65 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

theorem exp_neg_half_bounds : 0.6 ≤ Real.exp (-(1 / 2)) ∧ Real.exp (-(1 / 2)) ≤ 0.62 := by
  have h1 := exp_half_le
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  have hp := Real.exp_pos (1 / 2)
  rw [Real.exp_neg]
  constructor
  · rw [le_inv_comm₀ (by norm_num) hp]; linarith
  · rw [inv_le_comm₀ hp (by norm_num)]; linarith

theorem norm_one_sub_exp_ge__sol {w : ℂ} (hb : |w.im| ≤ 3.3) :
    0.38 * min 1 ‖w‖ ≤ ‖1 - Complex.exp w‖ := by
  have hsq := norm_one_sub_exp_sq w
  set a := w.re with ha
  set b := w.im with hb'
  have hn0 : 0 ≤ ‖1 - Complex.exp w‖ := norm_nonneg _
  have hmin : 0.38 * min 1 ‖w‖ ≤ 0.38 := by
    have := min_le_left 1 ‖w‖; linarith
  have hs0 : 0 ≤ 4 * Real.exp a * Real.sin (b / 2) ^ 2 := by positivity
  by_cases hbig : 1 / 2 ≤ |a|
  · -- `|1 - e^a| ≥ 0.39`
    have h1 : 0.38 ≤ |1 - Real.exp a| := by
      rcases le_abs'.mp hbig with h | h
      · have : Real.exp a ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.mpr (by linarith)
        have h2 := exp_neg_half_bounds.2
        rw [abs_of_pos (by linarith [Real.exp_pos a])]; linarith
      · have := Real.add_one_le_exp a
        rw [abs_of_neg (by linarith)]; linarith
    have h2 : 0.38 ^ 2 ≤ ‖1 - Complex.exp w‖ ^ 2 := by
      rw [hsq]; nlinarith [sq_abs (1 - Real.exp a), abs_nonneg (1 - Real.exp a)]
    have h3 : 0.38 ≤ ‖1 - Complex.exp w‖ := le_of_pow_le_pow_left₀ two_ne_zero hn0 h2
    linarith
  · push Not at hbig
    have hea : 0.6 ≤ Real.exp a := by
      have : Real.exp (-(1 / 2)) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith [neg_abs_le a])
      have h2 := exp_neg_half_bounds.1
      linarith
    have h1 : 0.6 * |a| ≤ |1 - Real.exp a| := by
      rcases le_or_gt 0 a with h | h
      · have := Real.add_one_le_exp a
        rw [abs_of_nonneg h, abs_of_nonpos (by linarith)]; nlinarith
      · have h3 : 1 - Real.exp a ≥ -a * Real.exp a := by
          have := Real.add_one_le_exp (-a)
          have h4 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos a]
        rw [abs_of_neg h, abs_of_pos (by nlinarith [Real.exp_pos a])]
        nlinarith
    have h2 : |b| / 2 / 2 ≤ |Real.sin (b / 2)| := by
      have hb2 : |b / 2| ≤ 1.65 := by rw [abs_div, abs_two]; linarith
      rcases le_or_gt 0 b with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_gt_three, abs_of_nonneg (show 0 ≤ b / 2 by linarith) ▸ hb2]))]
        exact sin_ge_half (by linarith) (by rw [abs_of_nonneg (by linarith)] at hb2; linarith)
      · have := sin_ge_half (x := -(b / 2)) (by linarith)
          (by rw [abs_of_neg (by linarith)] at hb2; linarith)
        rw [Real.sin_neg] at this
        rw [abs_of_neg h, abs_of_nonpos (by linarith)]
        linarith
    have h3 : 0.15 * (a ^ 2 + b ^ 2) ≤ ‖1 - Complex.exp w‖ ^ 2 := by
      rw [hsq]
      have e1 : 0.36 * a ^ 2 ≤ (1 - Real.exp a) ^ 2 := by
        have := mul_le_mul h1 h1 (by positivity) (abs_nonneg _)
        rw [← sq_abs (1 - Real.exp a), ← sq_abs a]; nlinarith
      have e2 : b ^ 2 / 16 ≤ Real.sin (b / 2) ^ 2 := by
        have := mul_le_mul h2 h2 (by positivity) (abs_nonneg _)
        rw [← sq_abs (Real.sin (b / 2)), ← sq_abs b]; nlinarith
      nlinarith
    have hw2 : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h4 : 0.38 * ‖w‖ ≤ ‖1 - Complex.exp w‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero hn0 ?_
      rw [mul_pow, hw2]; nlinarith
    have := min_le_right 1 ‖w‖
    nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_one_sub_exp_ge__sol := @SymBoolFunc.norm_one_sub_exp_ge__sol
