-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.sgs_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:21:29.539033+00:00
-- url     : https://prove2.me/submissions/c887254e-8337-441c-92c8-f53a2269c6d2

import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_76.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlkUUMapMuPRn
import Theorems.hex_a5.hex_74.Thm_Formalism_FourierDecayAlt_P_PBM_gv_unit
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_f0.hex_4a.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_unit
import Theorems.hex_f1.hex_f0.Thm_Formalism_FourierDecayAlt_P_BigCellDiagonalMap_leviElement_mul_mMap
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e2.hex_6d.Thm_Formalism_FourierDecayAlt_P_PBM_embG_conj_Rn
import Theorems.hex_f6.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBM_embG_conj_mMap
import Theorems.hex_2d.hex_84.Thm_Formalism_FourierDecayAlt_P_PBM_leviElement_inv
import Theorems.hex_11.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBM_rn_mul_neg
import Theorems.hex_ca.hex_fd.Thm_Formalism_FourierDecayAlt_P_PBM_uw_block
import Theorems.hex_84.hex_7e.Thm_Formalism_FourierDecayAlt_P_PBM_uw_mid
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_8b.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_RE_rearr_apply
import Theorems.hex_d0.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux4_mMap_mul_muP
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] Formalism.FourierDecayAlt.P.StabilizerDisintegration.RE.rearr_apply
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (z0 z0' : Fin (2 * 0 + k + 1) → ℂ) (h h' : Mt k r)
    (hh : Matrix.of h ∈ UWset k (r + 0) (liftVec k r 0 z0)) (hh' : Matrix.of h' ∈ UWset k (r + 0) (liftVec k r 0 z0'))
    (V V' : G.UT r → ℂ) (y y' : U.RC k r 0) (Z : Matrix (Fin r) (Fin r) ℂ) (γ0 : B.Mat k 0) :
    B.sgs ((h, psiR k r (y, V)), (h', psiR k r (y', V'))) (U.mMap k r 0 Z γ0) =
      (U.Rn k r 0 (rnAct (midB r 0 (Matrix.of h))⁻¹ y))⁻¹ *
        U.mMap k r 0 ((G.upper V)ᴴ * Z * G.upper V') ((midB r 0 (Matrix.of h))⁻¹ * γ0 * midB r 0 (Matrix.of h')) *
        U.Rn k r 0 (rnAct (midB r 0 (Matrix.of h'))⁻¹ y') := by
  set y1 := midB r 0 (Matrix.of h) with hy1def
  set y1' := midB r 0 (Matrix.of h') with hy1def'
  have hy1 : y1 ∈ UWset k 0 z0 := uw_mid r 0 z0 _ hh
  have hy1' : y1' ∈ UWset k 0 z0' := uw_mid r 0 z0' _ hh'
  have hH : (Matrix.of h : B.Mat k (r + 0)) = U.embG k r 0 y1 := by
    rw [← Dx2.Tower.lev_eq_embG, uw_block r 0 z0 _ hh]
  have hH' : (Matrix.of h' : B.Mat k (r + 0)) = U.embG k r 0 y1' := by
    rw [← Dx2.Tower.lev_eq_embG, uw_block r 0 z0' _ hh']
  have u1 := gv_unit hy1.1
  have uE : IsUnit (U.embG k r 0 y1).det := by
    rw [← Dx2.Tower.lev_eq_embG]; exact gv_unit (Dx2.Tower.lev_GV r 0 y1 hy1.1)
  have uE' : IsUnit (U.embG k r 0 y1').det := by
    rw [← Dx2.Tower.lev_eq_embG]; exact gv_unit (Dx2.Tower.lev_GV r 0 y1' hy1'.1)
  have uV : IsUnit (G.upper V).det := Dx2.SL.isUnit_up V
  have uRn : IsUnit (U.Rn k r 0 y).det := by
    refine Matrix.isUnit_det_of_right_inverse (B := U.Rn k r 0 (-y)) ?_
    exact PBM.rn_mul_neg y

  have hM1 : (U.muP k r 0 (G.upper V))⁻¹ * U.mMap k r 0 Z γ0 * U.muP k r 0 (G.upper V') =
      U.mMap k r 0 ((G.upper V)ᴴ * Z * G.upper V') γ0 := by
    rw [leviElement_inv _ uV, BigCellDiagonalMap.leviElement_mul_mMap _ _ _ ((G.upper V).isUnit_nonsing_inv_det uV), Ux4.mMap_mul_muP,
      Matrix.conjTranspose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ (by rw [Matrix.det_conjTranspose]; exact uV.star)]
  unfold B.sgs
  simp only [psiR, Matrix.of.apply_symm_apply]
  rw [hH, hH']
  set E := U.embG k r 0 y1
  set E' := U.embG k r 0 y1'
  have e1 : (U.Rn k r 0 (rnAct y1⁻¹ y))⁻¹ = E⁻¹ * (U.Rn k r 0 y)⁻¹ * E := by
    rw [← embG_conj_Rn y1 hy1.1 y, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ uE,
      Matrix.mul_assoc]
  have e2 : U.mMap k r 0 ((G.upper V)ᴴ * Z * G.upper V') (y1⁻¹ * γ0 * y1') =
      E⁻¹ * U.mMap k r 0 ((G.upper V)ᴴ * Z * G.upper V') γ0 * E' := (embG_conj_mMap y1 y1' u1 _ γ0).symm
  have e3 : U.Rn k r 0 (rnAct y1'⁻¹ y') = E'⁻¹ * U.Rn k r 0 y' * E' := (embG_conj_Rn y1' hy1'.1 y').symm
  rw [e1, e2, e3, ← hM1, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ uE, Matrix.mul_nonsing_inv_cancel_left _ _ uE']
end Formalism.FourierDecayAlt.P.PBM
