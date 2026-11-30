-- Prove2me | Definitions.hex_56.hex_55.Def_QEC_Coding_ExpanderCodes_LPSOriginalPrimeModularBranches
-- name    : QEC_Coding_ExpanderCodes_LPSOriginalPrimeModularBranches
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-07T02:14:47.792914+00:00
-- url     : https://prove2.me/theorems/56553ea3-8c22-4ec7-b2d7-02925deaa08f
-- title:
--   LPSOriginal Prime Modular Branches
-- statement:
--   Definitions and structural lemmas for LPSOriginal Prime Modular Branches, from The Lean-QECert contributors's pinned Lean-QECert development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalPrimeModularBranches.lean

import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
import Definitions.hex_2d.hex_66.Def_QEC_Coding_ExpanderCodes_LPSHeckeCosetCover
import Definitions.hex_db.hex_12.Def_QEC_Coding_ExpanderCodes_LPSHeckeCoefficients
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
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
namespace QEC.Coding.TannerLiftedProduct
open Filter Topology
open scoped UpperHalfPlane MatrixGroups
noncomputable section
def lpsOriginalPrimeBranch (p : ℕ) [Fact p.Prime]
    (m : Option (Fin p)) (τ : ℍ) : ℂ :=
  lpsOriginalJInvariant (lpsHeckeUpperGL ℝ p m • τ)
def lpsOriginalPrimeBranchSL (p : ℕ) (i : Option (Fin p)) : SL(2,ℤ) :=
  match i with
  | none => 1
  | some m => ⟨!![0,-1;1,(m.val:ℤ)],by simp [Matrix.det_fin_two]⟩
def lpsOriginalPrimeBranchInverseRealSL (p : ℕ) (i : Option (Fin p)) : 𝒮ℒ :=
  ⟨Matrix.SpecialLinearGroup.mapGL ℝ (lpsOriginalPrimeBranchSL p i)⁻¹,⟨_,rfl⟩⟩
def lpsOriginalPrimeBranchHolomorphic (p : ℕ) [Fact p.Prime]
    (i : Option (Fin p)) : LPSOriginalHolomorphicRing :=
  lpsOriginalHolomorphicPullback (lpsOriginalPrimeBranchInverseRealSL p i)
    (lpsOriginalJNHolomorphic p (Fact.out : p.Prime).pos)
def lpsOriginalPrimeFractionBranch (p : ℕ) [Fact p.Prime]
    (i : Option (Fin p)) : LPSOriginalHolomorphicFractionField :=
  algebraMap LPSOriginalHolomorphicRing LPSOriginalHolomorphicFractionField
    (lpsOriginalPrimeBranchHolomorphic p i)
end
end QEC.Coding.TannerLiftedProduct


