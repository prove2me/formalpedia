-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.coeff_jacobiSignedCubeSeriesRaw_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T22:32:08.225326+00:00
-- url     : https://prove2.me/submissions/230c353a-ec0b-469a-87e0-ad119c893869

import Definitions.hex_40.hex_2f.Def_QEC_Coding_ExpanderCodes_JacobiParityReindex
import Definitions.hex_ef.hex_1a.Def_QEC_Coding_ExpanderCodes_JacobiCubeReindex
import Theorems.hex_7e.hex_0d.Thm_QEC_Coding_TannerLiftedProduct_jacobiParitySign_add
import Theorems.hex_cd.hex_25.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiSignedCubeSeriesRaw
import Theorems.hex_ae.hex_31.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiSignedCubeSeries
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_d9.hex_d9.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedSquareSeries
import Theorems.hex_b1.hex_60.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiWeightedTriangularSeries
import Theorems.hex_36.hex_e0.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalBilateralTriangularSeries
import Theorems.hex_d2.hex_d4.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalIntegerThetaSeries
import Theorems.hex_85.hex_98.Thm_QEC_Coding_TannerLiftedProduct_coeff_rationalTriangularThetaSeries
import Theorems.hex_4f.hex_1b.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSixProduct
import Theorems.hex_99.hex_b3.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiEulerSquareProduct
import Theorems.hex_6e.hex_62.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiThetaProduct
import Theorems.hex_b2.hex_c0.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_jacobiTriangularProduct
import Theorems.hex_b4.hex_67.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalBilateralTriangularSeries
import Theorems.hex_55.hex_30.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalIntegerThetaSeries
import Theorems.hex_41.hex_45.Thm_QEC_Coding_TannerLiftedProduct_constantCoeff_rationalTriangularThetaSeries
import Theorems.hex_ba.hex_2a.Thm_QEC_Coding_TannerLiftedProduct_integerTriangularRoots_zero
import Theorems.hex_c3.hex_a1.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inl
import Theorems.hex_6f.hex_32.Thm_QEC_Coding_TannerLiftedProduct_jacobiParityReindex_inr
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedSquareSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiWeightedTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSixProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiEulerSquareProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiThetaProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_jacobiTriangularProduct
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalBilateralTriangularSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalIntegerThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.constantCoeff_rationalTriangularThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.integerTriangularRoots_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inl
attribute [local simp] QEC.Coding.TannerLiftedProduct.jacobiParityReindex_inr
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q


attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiSignedCubeSeriesRaw
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiSignedCubeSeries
section
namespace QEC.Coding.TannerLiftedProduct
open Finset PowerSeries
private theorem jacobiCubeCoeffWitnessWeight_eq_pairWeight
    {n : ℕ} (w : JacobiCubeCoeffWitness n) :
    jacobiCubeCoeffWitnessWeight w =
      jacobiCubePairWeight (jacobiCubeCoeffWitnessEquiv n w).1 := by
  rw [jacobiCubeCoeffWitnessWeight, jacobiCubePairWeight]
  change
    (jacobiParitySign w.2.1.1 * (2 * (w.2.1.1 : ℚ) + 1)) *
        (jacobiParitySign w.2.2.1 * (2 * (w.2.2.1 : ℚ) + 1)) =
      jacobiParitySign (w.2.1.1 + w.2.2.1) *
        (2 * (w.2.1.1 : ℚ) + 1) * (2 * (w.2.2.1 : ℚ) + 1)
  rw [← jacobiParitySign_add]
  ring
end QEC.Coding.TannerLiftedProduct
end

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Finset PowerSeries
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (n : ℕ) :
    PowerSeries.coeff n (jacobiSignedCubeSeriesRaw ^ 2) =
      ∑ p : JacobiCubePair n, jacobiCubePairWeight p.1 := by
  rw [pow_two, PowerSeries.coeff_mul, ← Finset.sum_attach]
  simp only [Finset.attach_eq_univ, coeff_jacobiSignedCubeSeriesRaw]
  calc
    (∑ ij : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n},
        (∑ k : {k : ℤ // k ∈ integerTriangularRoots (2 * ij.1.1)},
          jacobiParitySign k.1 * (2 * (k.1 : ℚ) + 1)) *
        ∑ l : {l : ℤ // l ∈ integerTriangularRoots (2 * ij.1.2)},
          jacobiParitySign l.1 * (2 * (l.1 : ℚ) + 1)) =
      ∑ w : JacobiCubeCoeffWitness n,
        jacobiCubeCoeffWitnessWeight w := by
          rw [Fintype.sum_sigma]
          apply Fintype.sum_congr
          intro ij
          rw [Fintype.sum_prod_type]
          exact Fintype.sum_mul_sum _ _
    _ = ∑ w : JacobiCubeCoeffWitness n,
        jacobiCubePairWeight (jacobiCubeCoeffWitnessEquiv n w).1 := by
      apply Fintype.sum_congr
      exact jacobiCubeCoeffWitnessWeight_eq_pairWeight
    _ = ∑ p : JacobiCubePair n, jacobiCubePairWeight p.1 :=
      Equiv.sum_comp (jacobiCubeCoeffWitnessEquiv n)
        (fun p : JacobiCubePair n => jacobiCubePairWeight p.1)
end QEC.Coding.TannerLiftedProduct
