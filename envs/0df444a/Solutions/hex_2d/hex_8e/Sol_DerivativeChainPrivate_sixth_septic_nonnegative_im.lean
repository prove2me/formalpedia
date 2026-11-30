-- Prove2me | solution 1 for DerivativeChainPrivate.sixth_septic_nonnegative_im
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-10-28T05:06:15.913185+00:00
-- url     : https://prove2.me/submissions/e58546dd-7645-4da4-8c22-6c5b229ca9b4

import Mathlib
import Definitions.hex_43.hex_e5.Def_DerivativeChainPrivate_SixthSepticAlgebra
import Definitions.hex_e4.hex_50.Def_DerivativeChainPrivate_SixthSepticErrorDerivative
import Definitions.hex_19.hex_94.Def_DerivativeChainPrivate_SixthSepticInverse
import Definitions.hex_c1.hex_a7.Def_DerivativeChainPrivate_SixthSepticTail
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_2f.hex_ed.Thm_DerivativeChainPrivate_sixth_septic_radicand_positive
import Theorems.hex_50.hex_4c.Thm_DerivativeChainPrivate_sixth_septic_tail_imaginary_axis
import Theorems.hex_84.hex_53.Thm_DerivativeChainPrivate_sixth_septic_upper_data
import Theorems.hex_c1.hex_60.Thm_DerivativeChainPrivate_sixth_septic_upper_graphs
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
namespace DerivativeChainPrivate
open scoped BigOperators

theorem sixth_septic_radicand_real (x : ℝ) : sixthSepticRadicand (x:ℂ) =
    ((1-(2618/699)*x+(2890/699)*x^2-(122825/81783)*x^3+(417605/981396)*x^4:ℝ):ℂ) := by
  simp [sixthSepticRadicand]
theorem sixth_septic_poly_real (x : ℝ) : sixthSepticPoly (x:ℂ) =
    ((1+x*(∑ i : Fin 20, sixthSepticCoeffs i*x^i.val):ℝ):ℂ) := by
  simp [sixthSepticPoly]
theorem sixth_septic_residual_real (x : ℝ) : sixthSepticResidual (x:ℂ) =
    ((∑ i : Fin 20, sixthSepticResidualCoeffs i*x^i.val : ℝ):ℂ) := by
  simp [sixthSepticResidual]
theorem sixth_septic_sqrt_real (x : ℝ) (hx : |x| ≤ 3/8) : Complex.sqrt (sixthSepticRadicand (x:ℂ)) =
    ((Real.sqrt (1-(2618/699)*x+(2890/699)*x^2-(122825/81783)*x^3+(417605/981396)*x^4):ℝ):ℂ) := by
  have hp := sixth_septic_radicand_positive (x:ℂ) (by simpa using hx)
  rw [sixth_septic_radicand_real,Complex.ofReal_re] at hp
  rw [sixth_septic_radicand_real,Complex.sqrt_of_nonneg (by exact_mod_cast hp.le),Complex.ofReal_re]

theorem sixth_septic_tail_real_axis (x : ℝ) (hx : x^2 ≤ 2/7) : (sixthSepticTail (x:ℂ)).im = 0 := by
  unfold sixthSepticTail
  rw [show (x:ℂ)^2 = ((x^2:ℝ):ℂ) by norm_cast]
  rw [sixth_septic_sqrt_real _ (by rw [abs_of_nonneg (sq_nonneg x)]; linarith),sixth_septic_poly_real,sixth_septic_residual_real]
  rw [← Complex.ofReal_pow]
  simp only [← Complex.ofReal_one,← Complex.ofReal_mul,← Complex.ofReal_sub,
    ← Complex.ofReal_add,← Complex.ofReal_neg,← Complex.ofReal_div,Complex.ofReal_im]



theorem sixth_septic_error_axes (x : ℝ) (hx : x^2 ≤ 2/7) :
    (sixthSepticError (x:ℂ)).im = 0 ∧ (sixthSepticError (Complex.I*(x:ℂ))).re = 0 := by
  constructor
  · rw [sixthSepticError,Complex.add_im,sixth_septic_tail_real_axis x hx,add_zero]
    norm_num [sixthSepticPolynomialError,Fin.sum_univ_succ,← Complex.ofReal_pow,Complex.mul_im,Complex.mul_re]
  · rw [sixthSepticError,Complex.add_re,sixth_septic_tail_imaginary_axis x hx,add_zero]
    norm_num [sixthSepticPolynomialError,Fin.sum_univ_succ,mul_pow,Complex.I_pow_eq_pow_mod,
      ← Complex.ofReal_pow,Complex.mul_im,Complex.mul_re] <;> norm_num [Complex.I_pow_three]
end DerivativeChainPrivate

theorem solution (β z : ℂ) (hR : 0≤β.re) (hI : 0≤β.im)
    (hx : 0<z.re) (hX : 7/2≤z.re^2)
    (hroot : (1360/13)*β^2*z-35*β*z^4+85*β*z^2-(1445/78)*β+
      z^7-7*z^5+(595/48)*z^3-(1445/312)*z=0) :
    0≤z.im ∧ (β.im=0 ↔ z.im=0) := by
  have hnonneg : 0≤z.im := by
    by_contra hn
    have hy : z.im<0 := lt_of_not_ge hn
    have hroot' : (1360/13)*(starRingEnd ℂ β)^2*(starRingEnd ℂ z)-
        35*(starRingEnd ℂ β)*(starRingEnd ℂ z)^4+85*(starRingEnd ℂ β)*(starRingEnd ℂ z)^2-
        (1445/78)*(starRingEnd ℂ β)+(starRingEnd ℂ z)^7-7*(starRingEnd ℂ z)^5+
        (595/48)*(starRingEnd ℂ z)^3-(1445/312)*(starRingEnd ℂ z)=0 := by
      simpa only [map_sub,map_add,map_mul,map_pow,map_div₀,map_ofNat,map_zero] using congrArg (starRingEnd ℂ) hroot
    obtain ⟨α,b,e,_,_,hp,_⟩:=sixth_septic_upper_data (starRingEnd ℂ β) (starRingEnd ℂ z)
      (by simpa using hx) (by simpa using neg_pos.mpr hy) (by simpa using hX) hroot'
    have hrat : 0≤(β/z).im := by
      rw [Complex.div_im,←sub_div]
      apply div_nonneg
      · have h1:=mul_nonneg hI hx.le
        have h2:=mul_nonpos_of_nonneg_of_nonpos hR hy.le
        linarith
      · exact Complex.normSq_nonneg z
    have he : (starRingEnd ℂ β)/(starRingEnd ℂ z)=starRingEnd ℂ (β/z) := by simp
    rw [he,Complex.conj_im] at hp
    linarith
  refine ⟨hnonneg,?_⟩
  constructor
  · intro hβ
    by_contra hzero
    have hy : 0<z.im := lt_of_le_of_ne hnonneg (Ne.symm hzero)
    obtain ⟨α,b,e,_,_,hp,_⟩:=sixth_septic_upper_data β z hx hy hX hroot
    have hn : (β/z).im≤0 := by
      rw [Complex.div_im,←sub_div,hβ,zero_mul,zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hR hy.le]) (Complex.normSq_nonneg z)
    linarith
  · intro hy
    have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hy]
    rw [he] at hroot
    have hxn : (z.re:ℂ)≠0 := by exact_mod_cast hx.ne'
    have hn : (z.re⁻¹)^2≤2/7 := by
      rw [inv_pow]
      exact (inv_le_comm₀ (sq_pos_of_pos hx) (by norm_num)).mpr (by norm_num; exact hX)
    have heIm : (sixthSepticRemainder (z.re:ℂ)).im=0 := by
      unfold sixthSepticRemainder
      rw [←Complex.ofReal_inv,Complex.add_im,(sixth_septic_error_axes _ hn).1]
      simp
    rcases sixth_septic_upper_graphs β (z.re:ℂ) (by simpa using hx) (by simpa using hX) hroot with hm|hp
    · have hi:=congrArg Complex.im hm
      simp [Complex.div_im,heIm,←Complex.ofReal_pow] at hi
      exact hi.resolve_right hx.ne'
    · have hi:=congrArg Complex.im hp
      simp [Complex.div_im,heIm,←Complex.ofReal_pow] at hi
      exact hi.resolve_right hx.ne'
