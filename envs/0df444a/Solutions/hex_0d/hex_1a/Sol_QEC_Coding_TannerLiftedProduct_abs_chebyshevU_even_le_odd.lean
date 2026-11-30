-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.abs_chebyshevU_even_le_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T08:46:20.167791+00:00
-- url     : https://prove2.me/submissions/97bb3f7f-0713-41ca-adcc-363206cf2933

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Dickson
import Definitions.hex_5f.hex_5a.Def_QEC_Coding_ExpanderCodes_LPSHeckePolynomial
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_even
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_odd

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Polynomial
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) :
    |(Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x| ≤
      ((2 * n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (((n + 1 : ℕ) : ℤ)) = 2 * (n : ℤ) + 2 by omega,
      Polynomial.Chebyshev.U_eq_two_mul_T_add_U]
    simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat]
    have hT := Polynomial.Chebyshev.abs_eval_T_real_le_one
      (2 * (n : ℤ) + 2) hx
    calc
      |2 * (Polynomial.Chebyshev.T ℝ (2 * (n : ℤ) + 2)).eval x +
          (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x| ≤
          |2 * (Polynomial.Chebyshev.T ℝ (2 * (n : ℤ) + 2)).eval x| +
            |(Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x| := abs_add_le _ _
      _ ≤ 2 + ((2 * n + 1 : ℕ) : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith
      _ = ((2 * (n + 1) + 1 : ℕ) : ℝ) := by push_cast; ring
end QEC.Coding.TannerLiftedProduct
