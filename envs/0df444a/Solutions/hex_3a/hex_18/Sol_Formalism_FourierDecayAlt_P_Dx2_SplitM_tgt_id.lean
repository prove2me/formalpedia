-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SplitM.tgt_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:33:58.510782+00:00
-- url     : https://prove2.me/submissions/3ba68c11-caaf-401b-b127-15547f3630e6

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_37.hex_37.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Cm_cs
import Theorems.hex_08.hex_df.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Cm_last
import Theorems.hex_8f.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_rowE_cs
import Theorems.hex_74.hex_27.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_rowE_last
import Theorems.hex_3e.hex_87.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_combined_coordinates_left
import Theorems.hex_b0.hex_18.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_combineUpperTriangular_inr
import Theorems.hex_96.hex_15.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_combU_inl
import Theorems.hex_ec.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_combU_inr
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_48.hex_cd.Thm_Formalism_FourierDecayAlt_P_Ux2_skewOf_diag
import Theorems.hex_5c.hex_1b.Thm_Formalism_FourierDecayAlt_P_Ux2_skewOf_lt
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SplitM
open Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.SplitM
theorem _root_.solution (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) (u : G.UT j → ℂ) :
    tgt ((x, u), lev3 (x, u) (e1 x1)) = (TX x1 x, TUU x1 u) := by
  simp only [tgt, perm8, lev3, lev2, lev1, e1]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · funext v b
    cases b using Fin.lastCases with
    | last => simp only [combC, rowE_last]; rw [Cm_last]
    | cast b => simp only [combC, rowE_cs]; rw [Cm_cs]
  · funext p
    obtain ⟨w, rfl⟩ := eL.surjective p
    rcases w with w | a
    · dsimp only
      rw [combined_coordinates_left]
      show x.2.1 w = Sm x1 x w.1.1.castSucc w.1.2.castSucc
      simp only [Sm, Fin.lastCases_castSucc]
      rw [Ux2.skewOf_lt _ w.2]
    · dsimp only
      rw [combineUpperTriangular_inr]
      show ncf (x, u) (cS x1) (cV x1) (cX x1) a = Sm x1 x a.castSucc (Fin.last j)
      simp only [Sm, Fin.lastCases_castSucc, Fin.lastCases_last, ncf, nc]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply]
      ring
  · funext a
    cases a using Fin.lastCases with
    | last =>
      dsimp only
      rw [rowE_last]
      show q2f (x, u) (cS x1) (cV x1) (cX x1) (s1 x1) = (Sm x1 x (Fin.last j) (Fin.last j)).im
      simp only [Sm, Fin.lastCases_last, q2f, q2L]
      simp
      ring
    | cast a =>
      dsimp only
      rw [rowE_cs]
      show x.2.2 a = (Sm x1 x a.castSucc a.castSucc).im
      simp only [Sm, Fin.lastCases_castSucc]
      rw [Ux2.skewOf_diag]; simp
  · funext p
    obtain ⟨w, rfl⟩ := eZ.surjective p
    rcases w with b | w
    · dsimp only
      rw [combU_inl]
      show unipotentTranslateCoord (x, u) (cS x1) b = (Um x1 * Dm (G.upper u)) 0 b.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Um, Dm, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, unipotentTranslateCoord, Pi.neg_apply]
      rw [← Matrix.vecMul_vecMul]
      simp [Matrix.vecMul, dotProduct, Finset.sum_neg_distrib]
    · dsimp only
      rw [combU_inr]
      show u w = (Um x1 * Dm (G.upper u)) w.1.1.succ w.1.2.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [Um, Dm, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      rw [Finset.sum_eq_single w.1.1]
      · simp [G.upper, G.strictUpper, w.2, ne_of_lt w.2]
      · intro c _ hc; simp [Matrix.one_apply_ne (Ne.symm hc)]
      · simp
end Formalism.FourierDecayAlt.P.Dx2.SplitM
