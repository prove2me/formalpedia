-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalPhaseCuspSeries_equalData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T02:01:15.323344+00:00
-- url     : https://prove2.me/submissions/785568ea-6c44-433b-a929-071d6f601c47

import Definitions.hex_a7.hex_41.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspPhaseResidue
import Definitions.hex_2f.hex_db.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspSeriesReduction
import Definitions.hex_7b.hex_64.Def_QEC_Coding_ExpanderCodes_LPSOriginalCosetCuspSeries
import Theorems.hex_3f.hex_ec.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalPhaseCuspNumerator_constant
import Theorems.hex_51.hex_70.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalPhaseCuspSeries_clear
import Theorems.hex_67.hex_ed.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalLevelRoot_neZero
import Theorems.hex_a3.hex_b0.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalLevelRoot_inversePower
import Theorems.hex_7e.hex_23.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalPhaseCuspSeries_ne_of_slope_lt
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_70.hex_93.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalCuspSeriesAlgebraMap_injective
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_even
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_odd
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] lpsOriginalLevelPhasePrime_isMaximal
attribute [local instance] lpsOriginalLevelPhaseResidue_field
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (R : Type*) [CommRing R] [IsDomain R]
    (N : ℕ) (hN : 0 < N) (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (ζ η : R) (hζ : ζ^N = 1) (hη : η^N = 1)
    (he : lpsOriginalPhaseCuspSeries R N m hm ζ =
      lpsOriginalPhaseCuspSeries R N n hn η) : m = n ∧ ζ = η := by
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim ((lpsOriginalPhaseCuspSeries_ne_of_slope_lt
        R N hN m n hm hn ζ η hη h) he)
    · exact h
    · exact False.elim ((lpsOriginalPhaseCuspSeries_ne_of_slope_lt
        R N hN n m hn hm η ζ hζ h) he.symm)
  refine ⟨hmn, ?_⟩
  subst n
  have hc := congrArg (fun j : lpsOriginalCuspSeriesRing R =>
    (algebraMap (PowerSeries R) (lpsOriginalCuspSeriesRing R) PowerSeries.X)^m * j) he
  rw [lpsOriginalPhaseCuspSeries_clear R N m hm ζ m (le_refl m),
    lpsOriginalPhaseCuspSeries_clear R N m hm η m (le_refl m)] at hc
  simp only [Nat.sub_self,pow_zero,one_mul] at hc
  have hs := lpsOriginalCuspSeriesAlgebraMap_injective R hc
  have hi := congrArg PowerSeries.constantCoeff hs
  rw [lpsOriginalPhaseCuspNumerator_constant,
    lpsOriginalPhaseCuspNumerator_constant] at hi
  apply mul_right_cancel₀ (pow_ne_zero (N-1)
    (lpsOriginalLevelRoot_neZero R N hN η hη))
  calc
    ζ * η^(N-1) = ζ * ζ^(N-1) := by rw [hi]
    _ = 1 := lpsOriginalLevelRoot_inversePower R N hN ζ hζ
    _ = η * η^(N-1) := (lpsOriginalLevelRoot_inversePower R N hN η hη).symm
end QEC.Coding.TannerLiftedProduct
