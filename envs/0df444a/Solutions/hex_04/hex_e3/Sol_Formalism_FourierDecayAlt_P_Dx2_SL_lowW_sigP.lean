-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SL.lowW_sigP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:39:38.420079+00:00
-- url     : https://prove2.me/submissions/9619ffcd-085c-450a-924c-8d2ad1f9e440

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
import Theorems.hex_5b.hex_17.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_cc
import Theorems.hex_bc.hex_1d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_cn
import Theorems.hex_18.hex_14.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_nc
import Theorems.hex_7b.hex_4f.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_nn
import Theorems.hex_1c.hex_e6.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_cn
import Theorems.hex_60.hex_9e.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_nc
import Theorems.hex_6a.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_cc
import Theorems.hex_ff.hex_89.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_nn
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SL
variable {ph n : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.SL
theorem _root_.solution (σ : Equiv.Perm (Fin ph)) (v : U.LW (sigP (n := n) σ) → ℂ) :
    U.lowW (sigP σ) v = U.blk2 (U.lowW σ (fun q => v (lwIn σ (Sum.inl q)))) 0
      (Matrix.of fun i j => v (lwIn σ (Sum.inr (i, j)))) 1 := by
  ext a b
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [b_cc]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, one_cc]
      congr 1
      by_cases h : j < i ∧ σ.symm j < σ.symm i
      · have h' : Fin.castAdd (n + 1) j < Fin.castAdd (n + 1) i ∧
            (sigP σ).symm (Fin.castAdd (n + 1) j) < (sigP σ).symm (Fin.castAdd (n + 1) i) := by
          rw [blockPerm_symm_castAdd, blockPerm_symm_castAdd]; exact h
        rw [dif_pos h, dif_pos h']; rfl
      · have h' : ¬ (Fin.castAdd (n + 1) j < Fin.castAdd (n + 1) i ∧
            (sigP σ).symm (Fin.castAdd (n + 1) j) < (sigP σ).symm (Fin.castAdd (n + 1) i)) := by
          rw [blockPerm_symm_castAdd, blockPerm_symm_castAdd]; exact h
        rw [dif_neg h, dif_neg h']
    | right j =>
      rw [b_cn]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, one_cn, Matrix.zero_apply, zero_add]
      rw [dif_neg]; intro h; have : ph + j.val < i.val := h.1; omega
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      rw [b_nc]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, one_nc, zero_add]
      have h' : Fin.castAdd (n + 1) j < Fin.natAdd ph i ∧
          (sigP σ).symm (Fin.castAdd (n + 1) j) < (sigP σ).symm (Fin.natAdd ph i) := by
        refine ⟨show j.val < ph + i.val by omega, ?_⟩
        rw [blockPerm_symm_castAdd, blockPerm_symm_natAdd]
        show (σ.symm j).val < ph + (Fin.rev i).val
        have := (σ.symm j).isLt; omega
      rw [dif_pos h']; rfl
    | right j =>
      rw [b_nn]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, one_nn]
      rw [dif_neg, add_zero]
      rintro ⟨h1, h2⟩
      rw [blockPerm_symm_natAdd, blockPerm_symm_natAdd] at h2
      have e1 : ph + j.val < ph + i.val := h1
      have e2 : ph + (Fin.rev j).val < ph + (Fin.rev i).val := h2
      simp only [Fin.val_rev] at e2; omega
end Formalism.FourierDecayAlt.P.Dx2.SL
