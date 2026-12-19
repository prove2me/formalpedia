-- Prove2me | solution 1 for DerivativeChainPrefixLaws.three_parent_covariance_det
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:44:41.367915+00:00
-- url     : https://prove2.me/submissions/bf937695-e1e2-4f6d-82ed-53e68e8f7d85

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix
open DerivativeChainPrefixLaws


theorem solution (w : Fin 3 → ℝ) (z : Fin 3 → ℂ) (u : ℂ)
    (hs : ∑ i,w i=1) (hm : ∑ i,(w i:ℂ)*z i=u) :
    (_root_.DerivativeChainPrefixLaws.centeredMomentMatrix w z u).det=w 0*w 1*w 2*
      ((z 1-z 0).re*(z 2-z 0).im-(z 1-z 0).im*(z 2-z 0).re)^2 := by
  have hw : w 2=1-w 0-w 1 := by
    simp only [Fin.sum_univ_three] at hs
    linarith
  rw [← hm]
  simp only [_root_.DerivativeChainPrefixLaws.centeredMomentMatrix,Matrix.det_fin_two,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,_root_.DerivativeChainPrefixLaws.planarVector,Fin.sum_univ_three,
    Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,hw]
  ring
