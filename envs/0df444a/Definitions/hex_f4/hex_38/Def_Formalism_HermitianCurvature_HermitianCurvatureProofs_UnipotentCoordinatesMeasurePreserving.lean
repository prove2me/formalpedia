-- Prove2me | Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:50:34.414864+00:00
-- url     : https://prove2.me/theorems/f4380e2e-d5ad-4ba8-a029-cc8d573ec764
-- title:
--   Unipotent Coordinates Measure Preserving
-- statement:
--   Definitions and structural lemmas for Unipotent Coordinates Measure Preserving, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UnipotentCoordinatesMeasurePreserving.lean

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
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_78.hex_52.Thm_Formalism_FourierDecayAlt_P_B2x2_levM_cont
import Theorems.hex_01.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_cont
import Theorems.hex_d0.hex_5f.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_mul
import Theorems.hex_17.hex_f9.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_one
import Theorems.hex_20.hex_7e.Thm_Formalism_FourierDecayAlt_P_B2x2_mulM_cont
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_f6.hex_fc.Thm_Formalism_FourierDecayAlt_P_B2x3_haarG
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_5a.hex_9a.Thm_Formalism_FourierDecayAlt_P_B2x3_herm_wb
import Theorems.hex_d7.hex_7f.Thm_Formalism_FourierDecayAlt_P_B2x4_Hpk_herm
import Theorems.hex_06.hex_46.Thm_Formalism_FourierDecayAlt_P_B2x4_Hpk_levPos
import Theorems.hex_5c.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x4_goodRowsProjector_apply_eq_sum
import Theorems.hex_d9.hex_54.Thm_Formalism_FourierDecayAlt_P_B2x4_heisG_apply
import Theorems.hex_26.hex_be.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_symm
import Theorems.hex_c5.hex_47.Thm_Formalism_FourierDecayAlt_P_B2x4_liftVec_last
import Theorems.hex_9d.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x4_liftVec_levPos
import Theorems.hex_00.hex_a2.Thm_Formalism_FourierDecayAlt_P_B2x4_liftVec_out
import Theorems.hex_71.hex_bb.Thm_Formalism_FourierDecayAlt_P_B2x4_sum_lift
import Theorems.hex_a1.hex_26.Thm_Formalism_FourierDecayAlt_P_B2x5_continuous_heis0
import Theorems.hex_d5.hex_3d.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_mul
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_one
import Theorems.hex_92.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x5_measurable_lmulM
import Theorems.hex_0f.hex_84.Thm_Formalism_FourierDecayAlt_P_B2x5_measurable_rmulF
import Theorems.hex_db.hex_61.Thm_Formalism_FourierDecayAlt_P_B2x5_shear
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_f9.hex_1a.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_self_real
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ed.hex_97.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_bvec_right
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_26.hex_2f.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_real
import Theorems.hex_5c.hex_d8.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_symm
import Theorems.hex_77.hex_43.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_jV_wbPart
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_92.hex_ff.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_mul
import Theorems.hex_1c.hex_06.Thm_Formalism_FourierDecayAlt_P_Ux2_kU_lt
import Theorems.hex_b6.hex_78.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_mul_symm
import Theorems.hex_71.hex_53.Thm_Formalism_FourierDecayAlt_P_Ux2_upper_uni
import Theorems.hex_93.hex_28.Thm_Formalism_FourierDecayAlt_P_Ux2_wMat_mul_apply
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_f9.hex_8f.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_mul
import Theorems.hex_c4.hex_c9.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_one
import Theorems.hex_a5.hex_aa.Thm_Formalism_FourierDecayAlt_P_Ux3_block_index_first_val
import Theorems.hex_ed.hex_56.Thm_Formalism_FourierDecayAlt_P_Ux3_block_index_last_val
import Theorems.hex_f4.hex_7b.Thm_Formalism_FourierDecayAlt_P_Ux3_block_index_middle_val
import Theorems.hex_72.hex_03.Thm_Formalism_FourierDecayAlt_P_Ux3_det_lowW
import Theorems.hex_81.hex_f8.Thm_Formalism_FourierDecayAlt_P_Ux3_det_upper
import Theorems.hex_70.hex_71.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_eq
import Theorems.hex_0a.hex_87.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_apply
import Theorems.hex_12.hex_a8.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_self
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_36.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_mul
import Theorems.hex_61.hex_46.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_one
import Theorems.hex_12.hex_ec.Thm_Formalism_FourierDecayAlt_P_Ux4_wMat_mul_self
import Theorems.hex_69.hex_e5.Thm_Formalism_FourierDecayAlt_P_Ux5_wMat_mul_self
import Theorems.hex_a7.hex_b7.Thm_Formalism_FourierDecayAlt_P_slice_membership
import Theorems.hex_1d.hex_d5.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_base_case
import Theorems.hex_7b.hex_f1.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_recursion
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_ba.hex_ec.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_herm
import Theorems.hex_02.hex_1f.Thm_PIQnLT_liftVec_out
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_e3.hex_74.Thm_PI_QnCovHatW_swap4
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_cc.hex_08.Thm_PI_QnWCellW_eI_ne_esI
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_36.hex_3e.Thm_PI_StabPairsW_herm_es
import Theorems.hex_d8.hex_27.Thm_PI_StabSplit_Alg_uniq
import Theorems.hex_e7.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_rowE
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain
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
section
open MeasureTheory Filter
namespace Formalism.FourierDecayAlt.P.Dx2.OrbJ
open Formalism.QuantumDeterminants
instance instBorelSS {k r : ℕ} : BorelSpace (Formalism.FourierDecayAlt.B.SS k r) := Prod.borelSpace
instance instBorelSSM {k r : ℕ} : BorelSpace (Formalism.FourierDecayAlt.B.SS k r × Mt k r) := Prod.borelSpace
section
variable {k r : ℕ}
end
section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
end
end Formalism.FourierDecayAlt.P.Dx2.OrbJ
namespace Formalism.FourierDecayAlt.P
open MeasureTheory Filter Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Dx2.OrbJ
end Formalism.FourierDecayAlt.P
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Formalism.FourierDecayAlt.P.Dx2.MN
variable {k ρ : ℕ}
theorem eB_mid (i : Fin (2 * ρ + k + 1)) : U.eB k 1 ρ (Sum.inl (Sum.inr i)) = levPos k 1 ρ i := by
  ext; rw [Ux3.block_index_middle_val]; simp [levPos]; omega
theorem eB_first_val : (U.eB k 1 ρ (Sum.inl (Sum.inl 0))).val = 0 := by rw [Ux3.block_index_first_val]; rfl
theorem eB_last_eq : U.eB k 1 ρ (Sum.inr 0) = B2x4.lastI k ρ := by
  ext; rw [Ux3.block_index_last_val]; simp [B2x4.lastI]; omega
theorem herm_bvec_lift (y : Fin (2 * ρ + k + 1) → ℂ) (q : Fin (2 * (1 + ρ) + k + 1)) :
    herm (Hpk k (1 + ρ)) (bvec q) (liftVec k 1 ρ y) = ∑ j, star (y j) * Hpk k (1 + ρ) (levPos k 1 ρ j) q := by
  have h : herm (Hpk k (1 + ρ)) (bvec q) (liftVec k 1 ρ y) = ∑ p, star (liftVec k 1 ρ y p) * Hpk k (1 + ρ) p q := by
    simp [herm, dotProduct, mulVec, bvec, Pi.single_apply]
  rw [h, B2x4.sum_lift]
  · simp only [B2x4.liftVec_levPos]
  · intro p hp; rw [B2x4.liftVec_out k ρ y p hp]; simp
theorem hpk_lev_first (j : Fin (2 * ρ + k + 1)) (q : Fin (2 * (1 + ρ) + k + 1)) (hq : q.val = 0) :
    Hpk k (1 + ρ) (levPos k 1 ρ j) q = 0 := by
  have := j.isLt
  unfold Hpk levPos
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
theorem hpk_lev_last (j : Fin (2 * ρ + k + 1)) :
    Hpk k (1 + ρ) (levPos k 1 ρ j) (B2x4.lastI k ρ) = 0 := by
  have := j.isLt
  unfold Hpk levPos B2x4.lastI
  split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
theorem herm_self_real (y : Fin (2 * ρ + k + 1) → ℂ) :
    (((herm (Hpk k ρ) y y).re : ℝ) : ℂ) = herm (Hpk k ρ) y y := by
  have h := B2x4.herm_symm _ (B2x4.Hpk_herm k ρ) y y
  apply Complex.ext
  · simp
  · have : (herm (Hpk k ρ) y y).im = 0 := by
      have h2 := congrArg Complex.im h
      simp at h2; linarith
    simp [this]
theorem cHc (c : Matrix (Fin (2 * ρ + k + 1)) (Fin 1) ℂ) :
    (cᴴ * Hpk k ρ * c) 0 0 = herm (Hpk k ρ) (fun i => c i 0) (fun i => c i 0) := by
  simp only [herm, dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
theorem rn_heis (x : U.RC k 1 ρ) : U.Rn k 1 ρ x = B2.heis0 k ρ (fun i => x.1 i 0, x.2.2 0) := by
  obtain ⟨c, q1, q2⟩ := x
  ext p q
  rw [← (U.eB k 1 ρ).apply_symm_apply p, ← (U.eB k 1 ρ).apply_symm_apply q]
  generalize (U.eB k 1 ρ).symm p = a
  generalize (U.eB k 1 ρ).symm q = b
  rw [Ux3.rn_eq, Ux3.block3_apply]
  simp only [B2.heis0, B2x4.heisG_apply, B2x4.goodRowsProjector_apply_eq_sum]
  have hlast : (B2x4.lastI k ρ).val = 2 * (1 + ρ) + k := rfl
  rcases a with ((a | a) | a) <;> rcases b with ((b | b) | b)
  ·
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    rw [herm_bvec_lift]
    simp [eB_first_val, hpk_lev_first _ _ eB_first_val, B2x4.liftVec_out k ρ _ _ (by rw [eB_first_val]; omega)]
    omega
  ·
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    rw [herm_bvec_lift, eB_mid]
    have h1 : U.eB k 1 ρ (Sum.inl (Sum.inl 0)) ≠ levPos k 1 ρ b := by
      intro h; have := congrArg Fin.val h; rw [eB_first_val] at this; simp [levPos] at this
    have h2 : ¬ ((levPos k 1 ρ b).val = 2 * (1 + ρ) + k) := by have := b.isLt; simp [levPos]; omega
    have hw : G.wMat 1 0 0 = 1 := by simp [G.wMat]
    simp only [B2x4.Hpk_levPos, if_neg h1, if_neg h2, eB_first_val, B2x4.liftVec_out k ρ _ _ (by rw [eB_first_val]; omega)]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hw]
  ·
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    rw [herm_bvec_lift, eB_last_eq]
    have h1 : U.eB k 1 ρ (Sum.inl (Sum.inl 0)) ≠ B2x4.lastI k ρ := by
      intro h; have := congrArg Fin.val h; rw [eB_first_val, hlast] at this; omega
    have hw : G.wMat 1 0 0 = 1 := by simp [G.wMat]
    have hs : G.strictUpper q1 0 0 = 0 := by simp [G.strictUpper]
    simp only [hpk_lev_last, if_neg h1, eB_first_val, B2x4.liftVec_out k ρ _ _ (by rw [eB_first_val]; omega), hlast]
    simp [Ux3.wMat_mul_apply, U.skewOf, B2.hb, hs, cHc, herm_self_real]
    ring
  ·
    have hb : b = 0 := Subsingleton.elim _ _
    subst hb
    rw [eB_mid]
    simp only [B2x4.liftVec_levPos]
    have h1 : levPos k 1 ρ a ≠ U.eB k 1 ρ (Sum.inl (Sum.inl 0)) := by
      intro h; have := congrArg Fin.val h; rw [eB_first_val] at this; simp [levPos] at this
    have h2 : ¬ (levPos k 1 ρ a).val = 0 := by simp [levPos]
    have h3 : ¬ (U.eB k 1 ρ (Sum.inl (Sum.inl 0))).val = 2 * (1 + ρ) + k := by rw [eB_first_val]; omega
    rw [if_neg h1, if_neg h2, if_neg h3]
    simp
  ·
    rw [eB_mid, eB_mid]
    simp only [B2x4.liftVec_levPos]
    have h2 : ¬ (levPos k 1 ρ a).val = 0 := by simp [levPos]
    have h3 : ¬ (levPos k 1 ρ b).val = 2 * (1 + ρ) + k := by have := b.isLt; simp [levPos]; omega
    have h4 : (levPos k 1 ρ a = levPos k 1 ρ b) ↔ a = b := by
      constructor
      · intro h; have := congrArg Fin.val h; simp [levPos] at this; exact Fin.ext this
      · intro h; rw [h]
    rw [if_neg h2, if_neg h3]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg (fun h => hab (h4.1 h))]; simp [Matrix.one_apply, hab]
  ·
    have hb : b = 0 := Subsingleton.elim _ _
    subst hb
    rw [eB_mid, eB_last_eq]
    simp only [B2x4.liftVec_levPos]
    have h1 : levPos k 1 ρ a ≠ B2x4.lastI k ρ := by
      intro h; have e := congrArg Fin.val h; rw [hlast] at e; have := a.isLt; simp [levPos] at e; omega
    have h2 : ¬ (levPos k 1 ρ a).val = 0 := by simp [levPos]
    rw [if_neg h1, if_neg h2, if_pos hlast]
    simp
  ·
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    rw [eB_last_eq]
    simp only [B2x4.liftVec_last]
    have h1 : B2x4.lastI k ρ ≠ U.eB k 1 ρ (Sum.inl (Sum.inl 0)) := by
      intro h; have := congrArg Fin.val h; rw [eB_first_val, hlast] at this; omega
    have h2 : ¬ (B2x4.lastI k ρ).val = 0 := by rw [hlast]; omega
    have h3 : ¬ (U.eB k 1 ρ (Sum.inl (Sum.inl 0))).val = 2 * (1 + ρ) + k := by rw [eB_first_val]; omega
    rw [if_neg h1, if_neg h2, if_neg h3]
    simp
  ·
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    rw [eB_last_eq, eB_mid]
    simp only [B2x4.liftVec_last]
    have h1 : B2x4.lastI k ρ ≠ levPos k 1 ρ b := by
      intro h; have e := congrArg Fin.val h; rw [hlast] at e; have := b.isLt; simp [levPos] at e; omega
    have h2 : ¬ (B2x4.lastI k ρ).val = 0 := by rw [hlast]; omega
    have h3 : ¬ (levPos k 1 ρ b).val = 2 * (1 + ρ) + k := by have := b.isLt; simp [levPos]; omega
    rw [if_neg h1, if_neg h2, if_neg h3]
    simp
  ·
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    rw [eB_last_eq]
    simp only [B2x4.liftVec_last]
    have h2 : ¬ (B2x4.lastI k ρ).val = 0 := by rw [hlast]; omega
    simp [hlast]
theorem embG_eq (y : B.Mat k ρ) : U.embG k 1 ρ y = ιLev k 1 ρ y := by
  ext p q
  rw [← (U.eB k 1 ρ).apply_symm_apply p, ← (U.eB k 1 ρ).apply_symm_apply q]
  generalize (U.eB k 1 ρ).symm p = a
  generalize (U.eB k 1 ρ).symm q = b
  rw [U.embG, Ux3.block3_apply]
  rcases a with ((a | a) | a) <;> rcases b with ((b | b) | b) <;>
    simp [ιLev, Ux3.block_index_first_val, Ux3.block_index_middle_val, Ux3.block_index_last_val, Matrix.one_apply]
  all_goals (have := a.isLt; have := b.isLt; rw [if_pos (by omega), if_pos (by omega)])
def heisM (x : B2.HPar k ρ) : Mt k (1 + ρ) := B2.heis0 k ρ x
def castMt {a b : ℕ} (h : a = b) (x : Mt k a) : Mt k b := Matrix.of.symm (D.castM h (Matrix.of x))
theorem castM_rfl {a : ℕ} (g : B.Mat k a) : D.castM rfl g = g := by
  ext i j; simp [D.castM]
theorem haar_cast {a b : ℕ} (h : a = b) (μ : Measure (Mt k a)) (hμ : B.IsHaarOn (Nset k a) μ) :
    B.IsHaarOn (Nset k b) (μ.map (castMt h)) := by
  subst h
  have : (castMt (k := k) (rfl : a = a)) = id := by
    funext x; simp [castMt, castM_rfl]
  rw [this, Measure.map_id]; exact hμ
instance isEmpty_upperTriangular_one : IsEmpty (G.UT 1) := ⟨fun ⟨⟨a, b⟩, h⟩ => by
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb; exact lt_irrefl _ h⟩
def phi (x : U.RC k 1 ρ) : B2.HPar k ρ := (fun i => x.1 i 0, x.2.2 0)
theorem phi_mp : MeasurePreserving (phi (k := k) (ρ := ρ)) volume volume := by
  have h1 : MeasurePreserving (fun (c : Fin (2 * ρ + k + 1) → Fin 1 → ℂ) (i : Fin (2 * ρ + k + 1)) => c i 0)
      volume volume := by
    have := measurePreserving_pi (fun _ : Fin (2 * ρ + k + 1) => (volume : Measure (Fin 1 → ℂ)))
      (fun _ => (volume : Measure ℂ)) (f := fun _ => MeasurableEquiv.funUnique (Fin 1) ℂ)
      (fun _ => measurePreserving_funUnique volume (Fin 1))
    exact this
  have hP : IsProbabilityMeasure (volume : Measure (G.UT 1 → ℂ)) := by
    rw [MeasureTheory.volume_pi, Measure.pi_of_empty]; infer_instance
  have h2 : MeasurePreserving (fun (q : (G.UT 1 → ℂ) × (Fin 1 → ℝ)) => q.2 0) volume volume := by
    have a := (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1))
    have b : MeasurePreserving (Prod.snd : (G.UT 1 → ℂ) × (Fin 1 → ℝ) → (Fin 1 → ℝ)) volume volume :=
      measurePreserving_snd
    exact a.comp b
  exact h1.prod h2
theorem castMt_cont {a b : ℕ} (h : a = b) : Continuous (castMt (k := k) h) := by
  subst h
  have : (castMt (k := k) (rfl : a = a)) = id := by
    funext x; simp [castMt, castM_rfl]
  rw [this]; exact continuous_id
theorem muN_succ (ρ : ℕ) [SigmaFinite (D.muN k ρ)] :
    D.muN k (ρ + 1) =
      (((B2.μHeis k ρ).prod ((D.muN k ρ).map (B2.levM k ρ))).map B2.mulM).map (castMt (Nat.add_comm 1 ρ)) := by
  have hfun : (fun x : U.RC k 1 ρ × Mt k ρ =>
      Matrix.of.symm (D.castM (Nat.add_comm 1 ρ) (U.Rn k 1 ρ x.1 * U.embG k 1 ρ (Matrix.of x.2)))) =
      castMt (Nat.add_comm 1 ρ) ∘ B2.mulM ∘
        Prod.map (heisM ∘ phi) (B2.levM k ρ) := by
    funext x
    simp only [Function.comp, castMt, B2.mulM, B2.levM, Prod.map, rn_heis, embG_eq, phi, heisM]
    rfl
  have hh0 : Measurable (heisM (k := k) (ρ := ρ)) := (show Continuous (heisM (k := k) (ρ := ρ)) from B2x5.continuous_heis0 k ρ).measurable
  have hh : Measurable (heisM (k := k) (ρ := ρ) ∘ phi) := hh0.comp phi_mp.measurable
  have hl : Measurable (B2.levM k ρ) := (B2x2.levM_cont k ρ).measurable
  have hm : Measurable (B2.mulM : Mt k (1 + ρ) × Mt k (1 + ρ) → Mt k (1 + ρ)) := B2x2.mulM_cont.measurable
  have hc : Measurable (castMt (k := k) (Nat.add_comm 1 ρ)) := (castMt_cont _).measurable
  have : SFinite (U.muRC k 1 ρ) := by unfold U.muRC; infer_instance
  show ((U.muRC k 1 ρ).prod (D.muN k ρ)).map _ = _
  rw [hfun, ← Measure.map_map hc (hm.comp (hh.prodMap hl)), ← Measure.map_map hm (hh.prodMap hl),
    ← Measure.map_prod_map _ _ hh hl]
  congr 3
  have : (U.muRC k 1 ρ).map (heisM ∘ phi) = ((U.muRC k 1 ρ).map phi).map heisM :=
    (Measure.map_map hh0 phi_mp.measurable).symm
  rw [this, U.muRC, phi_mp.map_eq]; rfl
theorem sigma_of_haar {a : ℕ} {S : Set (B.Mat k a)} {μ : Measure (Mt k a)} (h : B.IsHaarOn S μ) : SigmaFinite μ := by
  have : IsFiniteMeasureOnCompacts μ := ⟨h.finite_compact⟩
  infer_instance
theorem haar_zero : B.IsHaarOn (Nset k 0) (D.muN k 0) := by
  rw [Formalism.FourierDecayAlt.P.unipotent_haar_base_case k]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Measure.dirac _ _ = 0
    rw [Measure.dirac_apply]; simp only [Set.indicator_apply_eq_zero]; intro h; exact absurd rfl h
  · intro a ha
    rw [Set.mem_singleton_iff] at ha; subst ha
    show Measure.map _ (Measure.dirac _) = Measure.dirac _
    rw [Measure.map_dirac' (B2x5.measurable_lmulM 1)]
    congr 1; simp [lmulM]; rfl
  · intro a ha
    rw [Set.mem_singleton_iff] at ha; subst ha
    show Measure.map _ (Measure.dirac _) = Measure.dirac _
    rw [Measure.map_dirac' (B2x5.measurable_rmulF 1)]
    congr 1; simp [B.rmulF]; rfl
  · intro K _; show Measure.dirac _ K < ⊤; exact measure_lt_top _ _
  · show Measure.dirac _ ≠ 0; exact Measure.dirac_ne_zero
theorem haar : ∀ r : ℕ, B.IsHaarOn (Nset k r) (D.muN k r)
  | 0 => haar_zero
  | ρ + 1 => by
    have ih := haar ρ
    have := sigma_of_haar ih
    rw [muN_succ]
    exact haar_cast _ _ (Formalism.FourierDecayAlt.P.unipotent_haar_recursion k ρ _ ih)
end Formalism.FourierDecayAlt.P.Dx2.MN
end
section
open MeasureTheory Module Formalism.FourierDecayAlt NumberField
namespace Formalism.FourierDecayAlt.P.Dx2.NH
end Formalism.FourierDecayAlt.P.Dx2.NH
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k : ℕ}
theorem lev_eq_embG (o ρ : ℕ) (y : B.Mat k ρ) : ιLev k o ρ y = U.embG k o ρ y := by
  ext p q
  rw [← (U.eB k o ρ).apply_symm_apply p, ← (U.eB k o ρ).apply_symm_apply q]
  generalize (U.eB k o ρ).symm p = a
  generalize (U.eB k o ρ).symm q = b
  rw [U.embG, Ux3.block3_apply]
  rcases a with ((a | a) | a) <;> rcases b with ((b | b) | b) <;>
    simp [ιLev, Ux3.block_index_first_val, Ux3.block_index_middle_val, Ux3.block_index_last_val, Matrix.one_apply]
  all_goals (first | (have := a.isLt; have := b.isLt; rw [if_pos (by omega), if_pos (by omega)]) | (intros; exfalso; omega))
theorem lev_one (o ρ : ℕ) : ιLev k o ρ (1 : B.Mat k ρ) = 1 := by
  rw [lev_eq_embG, U.embG, Ux3.block3_one]
theorem lev_mul (o ρ : ℕ) (a b : B.Mat k ρ) : ιLev k o ρ (a * b) = ιLev k o ρ a * ιLev k o ρ b := by
  rw [lev_eq_embG, lev_eq_embG, lev_eq_embG, U.embG, U.embG, U.embG, Ux3.block3_mul]
  congr 1 <;> simp
theorem lev_GV (o ρ : ℕ) (y : B.Mat k ρ) (hy : y ∈ B.GV k ρ) : ιLev k o ρ y ∈ B.GV k (o + ρ) := by
  rw [lev_eq_embG]; exact (Formalism.FourierDecayAlt.P.slice_membership k o ρ).2.2 y hy
theorem lev_cont (o ρ : ℕ) : Continuous (ιLev k o ρ) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  simp only [ιLev]
  split_ifs
  all_goals first | exact (continuous_apply _).comp (continuous_apply _) | exact continuous_const
theorem sum_lift_gen (o ρ : ℕ) (F : Fin (2 * (o + ρ) + k + 1) → ℂ)
    (h : ∀ p : Fin (2 * (o + ρ) + k + 1), ¬ (o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o) → F p = 0) :
    ∑ p, F p = ∑ j : Fin (2 * ρ + k + 1), F (levPos k o ρ j) := by
  symm
  apply Finset.sum_bij_ne_zero (fun j _ _ => levPos k o ρ j)
  · intro _ _ _; exact Finset.mem_univ _
  · intro a _ _ b _ _ hab
    have := congrArg Fin.val hab; simp [levPos] at this; exact Fin.ext this
  · intro p _ hp
    have hr : o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o := by
      by_contra hc; exact hp (h p hc)
    refine ⟨⟨p.val - o, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
    · have e : levPos k o ρ ⟨p.val - o, by omega⟩ = p := by ext; simp [levPos]; omega
      rw [e]; exact hp
    · ext; simp [levPos]; omega
  · intro _ _ _; rfl
theorem liftVec_levPos_gen (o ρ : ℕ) (v : Fin (2 * ρ + k + 1) → ℂ) (j : Fin (2 * ρ + k + 1)) :
    liftVec k o ρ v (levPos k o ρ j) = v j := by
  have := j.isLt
  unfold liftVec levPos
  rw [dif_pos (by simp; omega)]
  congr 1; ext; simp
theorem liftVec_out_gen (o ρ : ℕ) (v : Fin (2 * ρ + k + 1) → ℂ) (p : Fin (2 * (o + ρ) + k + 1))
    (hp : ¬ (o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o)) : liftVec k o ρ v p = 0 := by
  unfold liftVec; rw [dif_neg hp]
theorem lev_levPos (o ρ : ℕ) (y : B.Mat k ρ) (i j : Fin (2 * ρ + k + 1)) :
    ιLev k o ρ y (levPos k o ρ i) (levPos k o ρ j) = y i j := by
  have := i.isLt; have := j.isLt
  unfold ιLev levPos
  rw [dif_pos (by simp; omega), dif_pos (by simp; omega)]
  congr 1 <;> ext <;> simp
theorem lev_out_row (o ρ : ℕ) (y : B.Mat k ρ) (p q : Fin (2 * (o + ρ) + k + 1))
    (hp : ¬ (o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o)) : ιLev k o ρ y p q = if p = q then 1 else 0 := by
  unfold ιLev; rw [dif_neg hp]
theorem lev_out_col (o ρ : ℕ) (y : B.Mat k ρ) (p q : Fin (2 * (o + ρ) + k + 1))
    (hq : ¬ (o ≤ q.val ∧ q.val < 2 * ρ + k + 1 + o)) : ιLev k o ρ y p q = if p = q then 1 else 0 := by
  unfold ιLev
  by_cases hp : o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o
  · rw [dif_pos hp, dif_neg hq, if_neg]; intro h; rw [h] at hp; exact hq hp
  · rw [dif_neg hp]
theorem lev_mulVec_lift (o ρ : ℕ) (y : B.Mat k ρ) (v : Fin (2 * ρ + k + 1) → ℂ) :
    ιLev k o ρ y *ᵥ liftVec k o ρ v = liftVec k o ρ (y *ᵥ v) := by
  funext p
  show ∑ q, ιLev k o ρ y p q * liftVec k o ρ v q = _
  rw [sum_lift_gen o ρ _ (fun q hq => by rw [liftVec_out_gen o ρ v q hq, mul_zero])]
  by_cases hp : o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o
  · have e : p = levPos k o ρ ⟨p.val - o, by omega⟩ := by ext; simp [levPos]; omega
    rw [e, liftVec_levPos_gen]
    simp only [lev_levPos, liftVec_levPos_gen]
    rfl
  · rw [liftVec_out_gen o ρ _ p hp]
    apply Finset.sum_eq_zero
    intro j _
    rw [lev_out_row o ρ y p _ hp, if_neg]
    · simp
    · intro h; apply hp; rw [h]; have := j.isLt; simp [levPos]; omega
theorem lev_mulVec_out (o ρ : ℕ) (y : B.Mat k ρ) (p : Fin (2 * (o + ρ) + k + 1))
    (hp : ¬ (o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o)) : ιLev k o ρ y *ᵥ bvec p = bvec p := by
  funext i
  simp only [mulVec, dotProduct, bvec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [lev_out_col o ρ y i p hp]
theorem bvec_levPos (o ρ : ℕ) (j : Fin (2 * ρ + k + 1)) : bvec (levPos k o ρ j) = liftVec k o ρ (bvec j) := by
  funext p
  by_cases hp : o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o
  · have e : p = levPos k o ρ ⟨p.val - o, by omega⟩ := by ext; simp [levPos]; omega
    rw [e, liftVec_levPos_gen]
    simp only [bvec, Pi.single_apply]
    congr 1
    apply propext; constructor
    · intro h; have := congrArg Fin.val h; simp [levPos] at this; exact Fin.ext this
    · intro h; rw [h]
  · rw [liftVec_out_gen o ρ _ p hp]
    simp only [bvec, Pi.single_apply]
    rw [if_neg]; intro h; apply hp; rw [h]; have := j.isLt; simp [levPos]; omega
theorem lev_UW (o ρ : ℕ) (z : Fin (2 * ρ + k + 1) → ℂ) (g : B.Mat k ρ) (hg : g ∈ UWset k ρ z) :
    ιLev k o ρ g ∈ UWset k (o + ρ) (liftVec k o ρ z) := by
  refine ⟨lev_GV o ρ g hg.1, fun a => ⟨?_, ?_⟩, ?_⟩
  · by_cases ha : a.val < o
    · exact lev_mulVec_out o ρ g _ (by simp [eI]; omega)
    · have e : eI k (o + ρ) a = levPos k o ρ (eI k ρ ⟨a.val - o, by omega⟩) := by
        ext; simp [eI, levPos]; omega
      rw [e, bvec_levPos, lev_mulVec_lift, (hg.2.1 ⟨a.val - o, by omega⟩).1]
  · by_cases ha : a.val < o
    · exact lev_mulVec_out o ρ g _ (by simp [esI]; omega)
    · have e : esI k (o + ρ) a = levPos k o ρ (esI k ρ ⟨a.val - o, by omega⟩) := by
        ext; simp [esI, levPos]; omega
      rw [e, bvec_levPos, lev_mulVec_lift, (hg.2.1 ⟨a.val - o, by omega⟩).2]
  · rw [lev_mulVec_lift, hg.2.2]
theorem castM_one {a b : ℕ} (h : a = b) : D.castM (k := k) h 1 = 1 := by
  subst h; exact MN.castM_rfl 1
theorem castM_mul {a b : ℕ} (h : a = b) (x y : B.Mat k a) : D.castM h (x * y) = D.castM h x * D.castM h y := by
  subst h; simp only [MN.castM_rfl]
theorem castV_rfl {a : ℕ} (v : Fin (2 * a + k + 1) → ℂ) : D.castV (rfl : a = a) v = v := by
  funext i; simp [D.castV]
theorem castM_UW {a b : ℕ} (h : a = b) (v : Fin (2 * a + k + 1) → ℂ) (g : B.Mat k a) (hg : g ∈ UWset k a v) :
    D.castM h g ∈ UWset k b (D.castV h v) := by
  subst h; rw [MN.castM_rfl, castV_rfl]; exact hg
theorem castM_cont {a b : ℕ} (h : a = b) : Continuous (D.castM (k := k) h) := by
  subst h
  have : D.castM (k := k) (rfl : a = a) = id := funext MN.castM_rfl
  rw [this]; exact continuous_id
theorem herm_wb {m : ℕ} (v : Fin (2 * m + k + 1) → ℂ) (hv : inWb k m v) :
    herm (Hpk k m) v v = herm (Hb k) (wbPart k m v) (wbPart k m v) := by
  have := TwoByOneBlock.herm_jV (k := k) (r := m) (wbPart k m v) (wbPart k m v)
  rwa [TwoByOneBlock.jV_wbPart hv] at this
theorem Tz_eq {m m' : ℕ} (v : Fin (2 * m + k + 1) → ℂ) (v' : Fin (2 * m' + k + 1) → ℂ) (hv : inWb k m v)
    (hv' : inWb k m' v') (h : wbPart k m v = wbPart k m' v') : Tz k m v = Tz k m' v' := by
  unfold Tz; rw [herm_wb v hv, herm_wb v' hv', h]
def zL {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * r + k + 1) → ℂ) : Fin (2 * ρ + k + 1) → ℂ :=
  fun i => z ⟨i.val + o, by omega⟩
theorem zL_wb {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) :
    inWb k ρ (zL o ρ h z) := by
  intro i hi; apply hz; simp only []; omega
theorem zL_wbPart {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * r + k + 1) → ℂ) :
    wbPart k ρ (zL o ρ h z) = wbPart k r z := by
  funext t; simp only [wbPart, zL, wI]; congr 1; ext; simp only []; omega
theorem zL_Tz {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) :
    Tz k ρ (zL o ρ h z) = Tz k r z :=
  Tz_eq _ _ (zL_wb o ρ h z hz) hz (zL_wbPart o ρ h z)
theorem lift_zL {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) :
    D.castV h (liftVec k o ρ (zL o ρ h z)) = z := by
  subst h
  rw [castV_rfl]
  funext p
  by_cases hp : o ≤ p.val ∧ p.val < 2 * ρ + k + 1 + o
  · unfold liftVec; rw [dif_pos hp]; simp only [zL]; congr 1; ext; simp only []; omega
  · rw [liftVec_out_gen o ρ _ p hp, hz p (by omega)]
theorem haar_norm {a : ℕ} {U : Set (B.Mat k a)} {μ : Measure (Mt k a)} (hμ : B.IsHaarOn U μ)
    (hU : IsCompact U) : B.IsHaarOn U ((μ Set.univ)⁻¹ • μ) ∧ ((μ Set.univ)⁻¹ • μ) Set.univ = 1 := by
  have hfin : μ Set.univ < ⊤ := by
    have h1 : μ Set.univ ≤ μ U + μ Uᶜ := measure_univ_le_add_compl _
    rw [hμ.conc, add_zero] at h1
    exact lt_of_le_of_lt h1 (hμ.finite_compact U hU)
  have h0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ.ne_zero
  have hc0 : (μ Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hfin.ne
  have hct : (μ Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr h0
  have hn : ((μ Set.univ)⁻¹ • μ) Set.univ = 1 := by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin.ne]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hn⟩
  · simp [hμ.conc]
  · intro a ha; rw [Measure.map_smul, hμ.left a ha]
  · intro a ha; rw [Measure.map_smul, hμ.right a ha]
  · intro K hK
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hct.lt_top (hμ.finite_compact K hK)
  · intro h; rw [h] at hn; simp at hn
theorem mem_lev {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z)
    (a : B.Mat k ρ) (ha : a ∈ UWset k ρ (zL o ρ h z)) : D.castM h (ιLev k o ρ a) ∈ UWset k r z := by
  have := castM_UW h _ _ (lev_UW o ρ _ a ha)
  rwa [lift_zL o ρ h z hz] at this
theorem rep_lev {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (π : B.Mat k r → (E →L[ℂ] E))
    (hπ : IsCRepOn (UWset k r z) π) :
    IsCRepOn (UWset k ρ (zL o ρ h z)) (fun y => π (D.castM h (ιLev k o ρ y))) := by
  refine ⟨?_, fun a ha b hb => ?_⟩
  · simp only [lev_one, castM_one, hπ.1]
  · simp only [lev_mul, castM_mul]
    exact hπ.2 _ (mem_lev o ρ h z hz a ha) _ (mem_lev o ρ h z hz b hb)
theorem sec_lev {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z z' : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z)
    (hz' : inWb k r z') (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hs : IsSection k r z z' μsec) :
    IsSection k ρ (zL o ρ h z) (zL o ρ h z') μsec := by
  unfold IsSection
  rw [zL_Tz o ρ h z hz, zL_Tz o ρ h z' hz', zL_wbPart, zL_wbPart]
  exact hs
def wMeas {m : ℕ} (z : Fin (2 * m + k + 1) → ℂ) (hz : inWb k m z) (hT : 0 < Tz k m z) : Measure (Mt k m) :=
  ((Classical.choose (B2x3.haarW k m z hz hT)) Set.univ)⁻¹ • Classical.choose (B2x3.haarW k m z hz hT)
theorem wMeas_spec {m : ℕ} (z : Fin (2 * m + k + 1) → ℂ) (hz : inWb k m z) (hT : 0 < Tz k m z) :
    B.IsHaarOn (UWset k m z) (wMeas z hz hT) ∧ wMeas z hz hT Set.univ = 1 :=
  haar_norm (Classical.choose_spec (B2x3.haarW k m z hz hT)) (B2x3.compactW k m z hz hT)
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def lvl {r : ℕ} (S : B.RealPlaceData k r Wp Wq) (o ρ : ℕ) (h : o + ρ = r) : B.RealPlaceData k ρ Wp Wq where
  z := zL o ρ h S.z
  z' := zL o ρ h S.z'
  π y := S.π (D.castM h (ιLev k o ρ y))
  π' y := S.π' (D.castM h (ιLev k o ρ y))
  μG := Classical.choose (B2x3.haarG k ρ)
  μW := wMeas (zL o ρ h S.z) (zL_wb o ρ h S.z S.z_mem) (by rw [zL_Tz o ρ h S.z S.z_mem]; exact S.T_pos)
  μN := D.muN k ρ
  μW' := wMeas (zL o ρ h S.z') (zL_wb o ρ h S.z' S.z'_mem) (by rw [zL_Tz o ρ h S.z' S.z'_mem]; exact S.T'_pos)
  μsec := S.μsec
  χ := S.χ
  k_pos := S.k_pos
  z_mem := zL_wb o ρ h S.z S.z_mem
  z'_mem := zL_wb o ρ h S.z' S.z'_mem
  T_pos := by rw [zL_Tz o ρ h S.z S.z_mem]; exact S.T_pos
  T'_pos := by rw [zL_Tz o ρ h S.z' S.z'_mem]; exact S.T'_pos
  π_rep := rep_lev o ρ h S.z S.z_mem S.π S.π_rep
  π'_rep := rep_lev o ρ h S.z' S.z'_mem S.π' S.π'_rep
  π_unitary := fun a ha v => S.π_unitary _ (mem_lev o ρ h S.z S.z_mem a ha) v
  π'_unitary := fun a ha v => S.π'_unitary _ (mem_lev o ρ h S.z' S.z'_mem a ha) v
  π_cont := S.π_cont.comp ((castM_cont h).comp (lev_cont o ρ)).continuousOn
    (fun a ha => mem_lev o ρ h S.z S.z_mem a ha)
  π'_cont := S.π'_cont.comp ((castM_cont h).comp (lev_cont o ρ)).continuousOn
    (fun a ha => mem_lev o ρ h S.z' S.z'_mem a ha)
  haarG := Classical.choose_spec (B2x3.haarG k ρ)
  haarW := (wMeas_spec _ _ _).1
  haarN := MN.haar ρ
  haarW' := (wMeas_spec _ _ _).1
  sec := sec_lev o ρ h S.z S.z' S.z_mem S.z'_mem S.μsec S.sec
  χ_smooth := S.χ_smooth
  χ_supp := S.χ_supp
  χ_int := S.χ_int
def tower {r : ℕ} (S : B.RealPlaceData k r Wp Wq) : ∀ j : ℕ, B.RealPlaceData k (r - j) Wp Wq
  | 0 => S
  | j + 1 => lvl S (min (j + 1) r) (r - (j + 1)) (by omega)
end Formalism.FourierDecayAlt.P.Dx2.Tower
end
section
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Formalism.FourierDecayAlt.P.Dx2.DF
variable {k r : ℕ}
abbrev ee (k r : ℕ) (a : Fin r) : Fin (2 * r + k + 1) → ℂ := bvec (eI k r a)
abbrev es (k r : ℕ) (a : Fin r) : Fin (2 * r + k + 1) → ℂ := bvec (esI k r a)
theorem herm_bvec_right (x : Fin (2 * r + k + 1) → ℂ) (p : Fin (2 * r + k + 1)) :
    herm (Hpk k r) x (bvec p) = ∑ j, Hpk k r p j * x j := by
  simp [herm, dotProduct, mulVec, bvec, Pi.single_apply]
theorem hpk_eI (a : Fin r) (j : Fin (2 * r + k + 1)) :
    Hpk k r (eI k r a) j = if j = esI k r a then 1 else 0 := by
  have ha := a.isLt
  unfold Hpk eI esI
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
theorem hpk_esI (a : Fin r) (j : Fin (2 * r + k + 1)) :
    Hpk k r (esI k r a) j = if j = eI k r a then 1 else 0 := by
  have ha := a.isLt
  unfold Hpk eI esI
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
theorem herm_ee (x : Fin (2 * r + k + 1) → ℂ) (a : Fin r) : herm (Hpk k r) x (ee k r a) = x (esI k r a) := by
  rw [herm_bvec_right]; simp [hpk_eI]
theorem herm_es (x : Fin (2 * r + k + 1) → ℂ) (a : Fin r) : herm (Hpk k r) x (es k r a) = x (eI k r a) := by
  rw [herm_bvec_right]; simp [hpk_esI]
theorem eI_ne_esI (a b : Fin r) : eI k r a ≠ esI k r b := by
  have := a.isLt; have := b.isLt
  intro h; have h' := congrArg Fin.val h; simp [eI, esI] at h'; omega
theorem eI_inj {a b : Fin r} : eI k r a = eI k r b ↔ a = b := by
  constructor
  · intro h; have h' := congrArg Fin.val h; simp [eI] at h'; exact Fin.ext h'
  · rintro rfl; rfl
theorem esI_inj {a b : Fin r} : esI k r a = esI k r b ↔ a = b := by
  have := a.isLt; have := b.isLt
  constructor
  · intro h; have h' := congrArg Fin.val h; simp [esI] at h'; exact Fin.ext (by omega)
  · rintro rfl; rfl
@[simp] theorem h_ee_ee (a b : Fin r) : herm (Hpk k r) (ee k r a) (ee k r b) = 0 := by
  rw [herm_ee]; simp [bvec, Pi.single_apply, eI_ne_esI]
@[simp] theorem h_ee_es (a b : Fin r) : herm (Hpk k r) (ee k r a) (es k r b) = if a = b then 1 else 0 := by
  rw [herm_es]; simp [bvec, Pi.single_apply, eI_inj, eq_comm]
@[simp] theorem h_es_ee (a b : Fin r) : herm (Hpk k r) (es k r a) (ee k r b) = if a = b then 1 else 0 := by
  rw [herm_ee]; simp [bvec, Pi.single_apply, esI_inj, eq_comm]
@[simp] theorem h_es_es (a b : Fin r) : herm (Hpk k r) (es k r a) (es k r b) = 0 := by
  rw [herm_es]; simp [bvec, Pi.single_apply, (eI_ne_esI b a).symm]
theorem wb_eI {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (a : Fin r) : w (eI k r a) = 0 :=
  hw _ (Or.inl (by simp [eI]))
theorem wb_esI {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (a : Fin r) : w (esI k r a) = 0 :=
  hw _ (Or.inr (by have := a.isLt; simp [esI]; omega))
theorem herm_symm' (u w : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) w u = star (herm (Hpk k r) u w) :=
  (B2x4.herm_symm _ (B2x4.Hpk_herm k r) u w).symm
@[simp] theorem h_w_ee {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (a : Fin r) :
    herm (Hpk k r) w (ee k r a) = 0 := by rw [herm_ee, wb_esI hw]
@[simp] theorem h_w_es {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (a : Fin r) :
    herm (Hpk k r) w (es k r a) = 0 := by rw [herm_es, wb_eI hw]
@[simp] theorem h_ee_w {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (a : Fin r) :
    herm (Hpk k r) (ee k r a) w = 0 := by rw [herm_symm', h_w_ee hw]; simp
@[simp] theorem h_es_w {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) (a : Fin r) :
    herm (Hpk k r) (es k r a) w = 0 := by rw [herm_symm', h_w_es hw]; simp
section iso
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
variable {ι : Type*} [Fintype ι]
def smap (u w Y : ι → Fin m → ℂ) (x : Fin m → ℂ) : Fin m → ℂ := x + ∑ i, herm H x (w i) • (Y i - u i)
def smat (u w Y : ι → Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => smap H u w Y (bvec b) a
end iso
section weyl
variable {k r : ℕ} (π : Equiv.Perm (Fin (r + 1)))
def piX (b : Fin r) : Fin r := if h : π b.castSucc = Fin.last r then b else (π b.castSucc).castPred h
theorem piX_spec (b : Fin r) (h : π b.castSucc ≠ Fin.last r) : (piX π b).castSucc = π b.castSucc := by
  simp [piX, h]
theorem piX_inj {b c : Fin r} (hb : π b.castSucc ≠ Fin.last r) (hc : π c.castSucc ≠ Fin.last r) :
    piX π b = piX π c ↔ b = c := by
  constructor
  · intro h
    have h' := congrArg Fin.castSucc h
    rw [piX_spec π b hb, piX_spec π c hc] at h'
    exact Fin.castSucc_injective _ (π.injective h')
  · rintro rfl; rfl
end weyl
section caseA
variable {k r : ℕ}
def uB (z' ν' : Fin (2 * r + k + 1) → ℂ) : (Fin r ⊕ Fin r) ⊕ Fin 2 → Fin (2 * r + k + 1) → ℂ
  | Sum.inl (Sum.inl b) => ee k r b
  | Sum.inl (Sum.inr b) => es k r b
  | Sum.inr j => ![z', ν'] j
def wB (z' ν' : Fin (2 * r + k + 1) → ℂ) (s : ℝ) : (Fin r ⊕ Fin r) ⊕ Fin 2 → Fin (2 * r + k + 1) → ℂ
  | Sum.inl (Sum.inl b) => es k r b
  | Sum.inl (Sum.inr b) => ee k r b
  | Sum.inr j => ![(-(1 / (s : ℂ) ^ 2)) • z', ν'] j
variable {z' ν' : Fin (2 * r + k + 1) → ℂ} {s : ℝ}
variable (π : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → ℂ)
def YA (z' ν' : Fin (2 * r + k + 1) → ℂ) (s : ℝ) (a0 b0 : Fin r) :
    (Fin r ⊕ Fin r) ⊕ Fin 2 → Fin (2 * r + k + 1) → ℂ
  | Sum.inl (Sum.inl b) => if b = b0 then (d b0.castSucc / (s : ℂ)) • (ν' - (s : ℂ)⁻¹ • z')
      else d b.castSucc • es k r (piX π b)
  | Sum.inl (Sum.inr b) => if b = b0 then (2 * conj (d b0.castSucc))⁻¹ • (z' + (s : ℂ) • ν')
      else (conj (d b.castSucc))⁻¹ • ee k r (piX π b)
  | Sum.inr j => ![d (Fin.last r) • es k r a0 - ((s : ℂ) ^ 2 / (2 * conj (d (Fin.last r)))) • ee k r a0,
      ((s : ℂ) / (2 * conj (d (Fin.last r)))) • ee k r a0 + (d (Fin.last r) / (s : ℂ)) • es k r a0] j
def YB (z' ν' : Fin (2 * r + k + 1) → ℂ) (s κ : ℝ) : (Fin r ⊕ Fin r) ⊕ Fin 2 → Fin (2 * r + k + 1) → ℂ
  | Sum.inl (Sum.inl b) => d b.castSucc • es k r (piX π b)
  | Sum.inl (Sum.inr b) => (conj (d b.castSucc))⁻¹ • ee k r (piX π b)
  | Sum.inr j => ![(d (Fin.last r) / (s : ℂ) ^ 2) • (((κ : ℂ) * (s : ℂ) ^ 2) • ν' - z'),
      (d (Fin.last r) / (s : ℂ) ^ 2) • (ν' - (κ : ℂ) • z')] j
end caseA
section sigma
variable {k r : ℕ} {z' ν' : Fin (2 * r + k + 1) → ℂ} {s : ℝ}
variable (Y : (Fin r ⊕ Fin r) ⊕ Fin 2 → Fin (2 * r + k + 1) → ℂ)
end sigma
section frame
variable {k r : ℕ}
def Wb (v : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ := fun i => if r ≤ i.val ∧ i.val ≤ r + k then v i else 0
variable (m₀ : B.Mat k r) (hmU : m₀ ∈ UH (Hpk k r)) (hme : ∀ a : Fin r, m₀ *ᵥ ee k r a = ee k r a)
  (hms : ∀ a : Fin r, m₀ *ᵥ es k r a = es k r a)
end frame
section prWlin
variable {k r : ℕ}
end prWlin
section adj
end adj
section assemble
variable {k r : ℕ}
end assemble
section caseAmain
variable {k r : ℕ}
end caseAmain
end Formalism.FourierDecayAlt.P.Dx2.DF
namespace Formalism.FourierDecayAlt.P.Dx2
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
section final
end final
end Formalism.FourierDecayAlt.P.Dx2
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
def c1v (x1 : U.RC k 1 (j + ρ)) : Fin (2 * (j + ρ) + k + 1) → ℂ := fun i => x1.1 i 0
def cX (x1 : U.RC k 1 (j + ρ)) : Fin j → ℂ := fun a => c1v x1 (U.eB k j ρ (Sum.inl (Sum.inl a)))
def cV (x1 : U.RC k 1 (j + ρ)) : Fin (2 * ρ + k + 1) → ℂ := fun v => c1v x1 (U.eB k j ρ (Sum.inl (Sum.inr v)))
def cS (x1 : U.RC k 1 (j + ρ)) : Fin j → ℂ := fun a => c1v x1 (U.eB k j ρ (Sum.inr a))
def s1 (x1 : U.RC k 1 (j + ρ)) : ℝ := x1.2.2 0
def nc (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) : Fin j → ℂ :=
  G.wMat j *ᵥ cX x1 - U.skewOf x.2 *ᵥ cS x1 + (1 / 2 : ℂ) • (((Matrix.of x.1)ᴴ * Hpk k ρ) *ᵥ cV x1)
def q2L (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) : ℝ :=
  s1 x1 + (star (cX x1) ⬝ᵥ (G.wMat j *ᵥ cS x1)).im + (star (cS x1) ⬝ᵥ (U.skewOf x.2 *ᵥ cS x1)).im +
    (star (cV x1) ⬝ᵥ (Hpk k ρ *ᵥ (Matrix.of x.1 *ᵥ cS x1))).im
def Cm (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) : Matrix (Fin (2 * ρ + k + 1)) (Fin (j + 1)) ℂ :=
  fun v b => Fin.lastCases (motive := fun _ => ℂ) (cV x1 v - (Matrix.of x.1 *ᵥ cS x1) v) (fun b' => x.1 v b') b
def Sm (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ :=
  fun a b => Fin.lastCases (motive := fun _ => ℂ)
    (Fin.lastCases (motive := fun _ => ℂ) (Complex.I * (q2L x1 x : ℂ)) (fun b' => -star (nc x1 x b')) b)
    (fun a' => Fin.lastCases (motive := fun _ => ℂ) (nc x1 x a') (fun b' => U.skewOf x.2 a' b') b) a
def Um (x1 : U.RC k 1 (j + ρ)) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ :=
  fun a b => Fin.cases (motive := fun _ => ℂ)
    (Fin.cases (motive := fun _ => ℂ) 1 (fun b' => -(Matrix.vecMul (star (cS x1)) (G.wMat j)) b') b)
    (fun a' => Fin.cases (motive := fun _ => ℂ) 0 (fun b' => (1 : Matrix (Fin j) (Fin j) ℂ) a' b') b) a
def Ut0 (x1 : U.RC k 1 (j + ρ)) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ :=
  fun a b => Fin.lastCases (motive := fun _ => ℂ)
    (Fin.lastCases (motive := fun _ => ℂ) 1 (fun _ => 0) b)
    (fun a' => Fin.lastCases (motive := fun _ => ℂ) (cS x1 a') (fun b' => (1 : Matrix (Fin j) (Fin j) ℂ) a' b') b) a
def TX (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) : U.RC k (j + 1) ρ :=
  (fun v b => Cm x1 x v b, (fun p => Sm x1 x p.1.1 p.1.2, fun a => (Sm x1 x a a).im))
def TU (x1 : U.RC k 1 (j + ρ)) : G.UT (j + 1) → ℂ := fun p => Um x1 p.1.1 p.1.2
theorem hh (k j ρ : ℕ) : 2 * ((j + 1) + ρ) + k + 1 = 2 * (1 + (j + ρ)) + k + 1 := by omega
def Dm (q : Matrix (Fin j) (Fin j) ℂ) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ :=
  fun a b => Fin.cases (motive := fun _ => ℂ) (Fin.cases (motive := fun _ => ℂ) 1 (fun _ => 0) b)
    (fun a' => Fin.cases (motive := fun _ => ℂ) 0 (fun b' => q a' b') b) a
def TUU (x1 : U.RC k 1 (j + ρ)) (u : G.UT j → ℂ) : G.UT (j + 1) → ℂ :=
  fun p => (Um x1 * Dm (G.upper u)) p.1.1 p.1.2
end Formalism.FourierDecayAlt.P.Dx2.Split
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Formalism.FourierDecayAlt.P.Dx2.SplitM
open Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
theorem det_upper (u : G.UT j → ℂ) : (G.upper u).det = 1 := by
  have hu := Ux2.upper_uni u
  rw [Matrix.det_of_isUpperTriangular]
  · simp [hu.1]
  · intro a b hab
    exact hu.2 a b (Ux2.kU_lt.mpr hab)
section fibre
variable (k j ρ)
abbrev Bs := U.RC k j ρ × (G.UT j → ℂ)
abbrev Fs := (((Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) × (Fin j → ℂ)) × ℝ
variable {k j ρ}
def unipotentTranslateCoord (b : Bs k j ρ) (s : Fin j → ℂ) : Fin j → ℂ := -(Matrix.vecMul (star s) (G.wMat j * G.upper b.2))
def ncf (b : Bs k j ρ) (s : Fin j → ℂ) (v : Fin (2 * ρ + k + 1) → ℂ) (a : Fin j → ℂ) : Fin j → ℂ :=
  G.wMat j *ᵥ a + (-(U.skewOf b.1.2 *ᵥ s) + (1 / 2 : ℂ) • (((Matrix.of b.1.1)ᴴ * Hpk k ρ) *ᵥ v))
def q2f (b : Bs k j ρ) (s : Fin j → ℂ) (v : Fin (2 * ρ + k + 1) → ℂ) (a : Fin j → ℂ) (t : ℝ) : ℝ :=
  t + ((star a ⬝ᵥ (G.wMat j *ᵥ s)).im + (star s ⬝ᵥ (U.skewOf b.1.2 *ᵥ s)).im +
    (star v ⬝ᵥ (Hpk k ρ *ᵥ (Matrix.of b.1.1 *ᵥ s))).im)
def lev1 (b : Bs k j ρ) (p : (Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) : (Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ) :=
  (unipotentTranslateCoord b p.1, p.2 - Matrix.of b.1.1 *ᵥ p.1)
def lev2 (b : Bs k j ρ) (p : ((Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) × (Fin j → ℂ)) :
    ((Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) × (Fin j → ℂ) :=
  (lev1 b p.1, ncf b p.1.1 p.1.2 p.2)
def lev3 (b : Bs k j ρ) (p : Fs k j ρ) : Fs k j ρ := (lev2 b p.1, q2f b p.1.1.1 p.1.1.2 p.1.2 p.2)
end fibre
def swapIx : U.Ix k j ρ ≃ U.Ix k j ρ where
  toFun := fun z => match z with
    | Sum.inl (Sum.inl a) => Sum.inr a
    | Sum.inl (Sum.inr v) => Sum.inl (Sum.inr v)
    | Sum.inr a => Sum.inl (Sum.inl a)
  invFun := fun z => match z with
    | Sum.inl (Sum.inl a) => Sum.inr a
    | Sum.inl (Sum.inr v) => Sum.inl (Sum.inr v)
    | Sum.inr a => Sum.inl (Sum.inl a)
  left_inv := by rintro ((a | v) | a) <;> rfl
  right_inv := by rintro ((a | v) | a) <;> rfl
def e1 (x1 : U.RC k 1 (j + ρ)) : Fs k j ρ := (((cS x1, cV x1), cX x1), s1 x1)
instance isEmpty_upperTriangular_one : IsEmpty (G.UT 1) := ⟨fun ⟨⟨a, b⟩, h⟩ => by
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb; exact lt_irrefl _ h⟩
def eL : G.UT j ⊕ Fin j ≃ G.UT (j + 1) where
  toFun := fun z => match z with
    | Sum.inl p => ⟨(p.1.1.castSucc, p.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr p.2⟩
    | Sum.inr a => ⟨(a.castSucc, Fin.last j), Fin.castSucc_lt_last a⟩
  invFun := fun q =>
    if h : q.1.2 = Fin.last j then
      Sum.inr (q.1.1.castPred (Fin.ne_last_of_lt (h ▸ q.2)))
    else
      Sum.inl ⟨(q.1.1.castPred (Fin.ne_last_of_lt q.2), q.1.2.castPred h), by
        rw [Fin.castPred_lt_castPred_iff]; exact q.2⟩
  left_inv := by
    rintro (p | a)
    · have : p.1.2.castSucc ≠ Fin.last j := Fin.castSucc_ne_last _
      simp [this]
    · simp
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    by_cases hb : b = Fin.last j
    · subst hb; simp
    · simp [hb]
def eZ : Fin j ⊕ G.UT j ≃ G.UT (j + 1) where
  toFun := fun z => match z with
    | Sum.inl b => ⟨(0, b.succ), Fin.succ_pos b⟩
    | Sum.inr p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.mpr p.2⟩
  invFun := fun q =>
    if h : q.1.1 = 0 then
      Sum.inl (q.1.2.pred (Fin.ne_zero_of_lt (h ▸ q.2)))
    else
      Sum.inr ⟨(q.1.1.pred h, q.1.2.pred (Fin.ne_zero_of_lt q.2)), by
        rw [Fin.pred_lt_pred_iff]; exact q.2⟩
  left_inv := by
    rintro (b | p)
    · simp
    · have : p.1.1.succ ≠ 0 := Fin.succ_ne_zero _
      simp [this]
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
section combine
def rowE {α : Type*} [MeasurableSpace α] (p : (Fin j → α) × α) : Fin (j + 1) → α :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => α) (Fin.last j)).symm (p.2, p.1)
def combC (p : (Fin (2 * ρ + k + 1) → Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) :
    Fin (2 * ρ + k + 1) → Fin (j + 1) → ℂ := fun v => rowE (p.1 v, p.2 v)
def combineUpperTriangularCoords (p : (G.UT j → ℂ) × (Fin j → ℂ)) : G.UT (j + 1) → ℂ :=
  MeasurableEquiv.piCongrLeft (fun _ : G.UT (j + 1) => ℂ) eL ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).symm p)
def combU (p : (Fin j → ℂ) × (G.UT j → ℂ)) : G.UT (j + 1) → ℂ :=
  MeasurableEquiv.piCongrLeft (fun _ : G.UT (j + 1) => ℂ) eZ ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).symm p)
end combine
abbrev Ts := (((Fin (2 * ρ + k + 1) → Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) ×
    (((G.UT j → ℂ) × (Fin j → ℂ)) × ((Fin j → ℝ) × ℝ))) × ((Fin j → ℂ) × (G.UT j → ℂ))
def perm8 (q : Bs k j ρ × Fs k j ρ) : Ts (k := k) (j := j) (ρ := ρ) :=
  (((q.1.1.1, q.2.1.1.2), ((q.1.1.2.1, q.2.1.2), (q.1.1.2.2, q.2.2))), (q.2.1.1.1, q.1.2))
def tgt (q : Bs k j ρ × Fs k j ρ) : U.RC k (j + 1) ρ × (G.UT (j + 1) → ℂ) :=
  ((combC (perm8 q).1.1, (combineUpperTriangularCoords (perm8 q).1.2.1, rowE (perm8 q).1.2.2)), combU (perm8 q).2)
end Formalism.FourierDecayAlt.P.Dx2.SplitM
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Formalism.FourierDecayAlt.P.Dx2.SplitF
open Formalism.FourierDecayAlt.P.Dx2.Split Formalism.FourierDecayAlt.P.Dx2.SplitM Formalism.FourierDecayAlt.P.Dx2.MN
variable {k : ℕ}
def Psi (k j ρ : ℕ) (z : U.RC k j ρ × ((G.UT j → ℂ) × Mt k ρ)) : Mt k (j + ρ) :=
  Matrix.of.symm (U.Rn k j ρ z.1 * U.muP k j ρ (G.upper z.2.1) * U.embG k j ρ (Matrix.of z.2.2))
def Phi (k j ρ : ℕ) (z : U.RC k 1 (j + ρ) × (U.RC k j ρ × ((G.UT j → ℂ) × Mt k ρ))) :
    U.RC k (j + 1) ρ × ((G.UT (j + 1) → ℂ) × Mt k ρ) :=
  (TX z.1 z.2.1, (TUU z.1 z.2.2.1, z.2.2.2))
end Formalism.FourierDecayAlt.P.Dx2.SplitF
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P.Dx2.Rad
section pattern
variable {m : ℕ} (w : Equiv.Perm (Fin m))
def low (x : C2.Lstidx w → ℂ) : Matrix (Fin m) (Fin m) ℂ := C2.lowOf (fun q : C2.Lstidx w => q.1) x
variable (d : Fin m → ℂ) (hd : ∀ a, d a ≠ 0)
include hd
end pattern
section posG
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
variable {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) (hpos : 0 < Gf k r D.z D.z' γ)
include hγ hpos
variable {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d)
include hd hZ
end posG
structure Good {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (γ : B.Mat k r) (w : Equiv.Perm (Fin (r + 1)))
    (d : Fin (r + 1) → ℂ) : Prop where
  ex : ∀ x : C2.Lstidx w → ℂ, ∃ ρ ∈ C6.Rset γ, C2.uMap k r D.z ρ = (low w x)ᴴ
  inj : Set.InjOn (C2.uMap k r D.z) (C6.Rset γ)
  lst : ∀ ρ ∈ C6.Rset γ, (C2.uMap k r D.z ρ)ᴴ ∈ C2.Lstg (C2.monoP w d)
section meas
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hG : Good D γ w d)
def rhoF (γ : B.Mat k r) (w : Equiv.Perm (Fin (r + 1))) (x : C2.Lstidx w → ℂ) : B.Mat k r := Formalism.FourierDecayAlt.D.rhoOfU D γ (low w x)ᴴ
include hγ hd hG
omit hγ hd hG in

def phi0 (w : Equiv.Perm (Fin (r + 1))) (x : Mt k r) : C2.Lstidx w → ℂ :=
  fun q => conj (C2.uMap k r D.z (Matrix.of x) q.1.2 q.1.1)
end meas
section shears
variable {m : ℕ} (w : Equiv.Perm (Fin m))
def rank (q : C2.Lstidx w) : ℕ := q.1.1.val - q.1.2.val
def Tl (L0 : Matrix (Fin m) (Fin m) ℂ) (x : C2.Lstidx w → ℂ) : C2.Lstidx w → ℂ :=
  fun q => (low w x * L0) q.1.1 q.1.2
def Tr (L0 : Matrix (Fin m) (Fin m) ℂ) (x : C2.Lstidx w → ℂ) : C2.Lstidx w → ℂ :=
  fun q => (L0 * low w x) q.1.1 q.1.2
end shears
section haarPos
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
variable {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hG : Good D γ w d)
include hγ hd hG
end haarPos
section degen
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
def yv (γ : B.Mat k r) (b : Fin r) : Fin (2 * r + k + 1) → ℂ := γ *ᵥ DF.ee k r b
include hB in
theorem w_cs (b : Fin r) : w b.castSucc ≠ Fin.last r := by
  intro h; rw [← hB] at h; exact Fin.castSucc_ne_last b (w.injective h)
include hB in
theorem piX_bij : Function.Bijective (DF.piX w) := by
  refine Function.Injective.bijective_of_finite fun b c h => ?_
  exact (DF.piX_inj w (w_cs hB b) (w_cs hB c)).mp h
def sX (hB : w (Fin.last r) = Fin.last r) : Equiv.Perm (Fin r) := Equiv.ofBijective _ (piX_bij hB)
end degen
section degen2
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
def uvD (γ : B.Mat k r) : Fin r ⊕ Fin r → Fin (2 * r + k + 1) → ℂ
  | Sum.inl a => DF.ee k r a
  | Sum.inr b => yv γ b
def wvD (γ : B.Mat k r) (d : Fin (r + 1) → ℂ) (hB : w (Fin.last r) = Fin.last r) :
    Fin r ⊕ Fin r → Fin (2 * r + k + 1) → ℂ
  | Sum.inl a => (d ((sX hB).symm a).castSucc)⁻¹ • yv γ ((sX hB).symm a)
  | Sum.inr b => (star (d b.castSucc))⁻¹ • DF.ee k r (sX hB b)
def YD (γ : B.Mat k r) (u u' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Fin r ⊕ Fin r → Fin (2 * r + k + 1) → ℂ
  | Sum.inl b => ∑ a, u a.castSucc b.castSucc • DF.ee k r a
  | Sum.inr b => ∑ c, u' c.castSucc b.castSucc • yv γ c
include hγ hd hZ hB
end degen2
section degen3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
include hγ hd hZ hB
end degen3
section degen4
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
def uP (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → ℂ) (x : C2.Lstidx w → ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := (C2.monoP w d)⁻¹ * (low w x)⁻¹ * C2.monoP w d
def rhoD (γ : B.Mat k r) (hB : w (Fin.last r) = Fin.last r) (d : Fin (r + 1) → ℂ) (x : C2.Lstidx w → ℂ) :
    B.Mat k r :=
  DF.smat (Hpk k r) (uvD γ) (wvD γ d hB) (YD γ (low w x)ᴴ (uP w d x))
include hγ hd hZ hB
end degen4
section degen5
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
include hγ hd hZ hB
end degen5
section degen6
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
include hγ hd hZ hB
end degen6
section gen
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d)
end gen
section degenInj
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
include hγ hd hZ hB
end degenInj
section final
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
end final
end Formalism.FourierDecayAlt.P.Dx2.Rad
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
namespace Formalism.FourierDecayAlt.P.Dx2.VV
section law
variable {k r : ℕ}
def Tp (hA nA hB nB : B.Mat k r) (p : B.SS k r) : B.SS k r :=
  ((Matrix.of.symm (hA * Matrix.of p.1.1), Matrix.of.symm (hA * nA * Matrix.of p.1.2 * hA⁻¹)),
   (Matrix.of.symm (hB * Matrix.of p.2.1), Matrix.of.symm (hB * nB * Matrix.of p.2.2 * hB⁻¹)))
def Tq (hA nA hB nB : B.Mat k r) (p : B.SS k r) : B.SS k r :=
  ((Matrix.of.symm (hA⁻¹ * Matrix.of p.1.1), Matrix.of.symm (nA⁻¹ * hA⁻¹ * Matrix.of p.1.2 * hA)),
   (Matrix.of.symm (hB⁻¹ * Matrix.of p.2.1), Matrix.of.symm (nB⁻¹ * hB⁻¹ * Matrix.of p.2.2 * hB)))
theorem cont_Tp (hA nA hB nB : B.Mat k r) : Continuous (Tp hA nA hB nB) := by
  unfold Tp
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.prodMk ?_ ?_)
  · exact continuous_const.matrix_mul (continuous_fst.fst : Continuous fun p : B.SS k r => (Matrix.of p.1.1 : B.Mat k r))
  · exact ((continuous_const.matrix_mul
      (continuous_fst.snd : Continuous fun p : B.SS k r => (Matrix.of p.1.2 : B.Mat k r))).matrix_mul continuous_const)
  · exact continuous_const.matrix_mul (continuous_snd.fst : Continuous fun p : B.SS k r => (Matrix.of p.2.1 : B.Mat k r))
  · exact ((continuous_const.matrix_mul
      (continuous_snd.snd : Continuous fun p : B.SS k r => (Matrix.of p.2.2 : B.Mat k r))).matrix_mul continuous_const)
theorem cont_Tq (hA nA hB nB : B.Mat k r) : Continuous (Tq hA nA hB nB) := by
  unfold Tq
  refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.prodMk ?_ ?_)
  · exact continuous_const.matrix_mul (continuous_fst.fst : Continuous fun p : B.SS k r => (Matrix.of p.1.1 : B.Mat k r))
  · exact ((continuous_const.matrix_mul
      (continuous_fst.snd : Continuous fun p : B.SS k r => (Matrix.of p.1.2 : B.Mat k r))).matrix_mul continuous_const)
  · exact continuous_const.matrix_mul (continuous_snd.fst : Continuous fun p : B.SS k r => (Matrix.of p.2.1 : B.Mat k r))
  · exact ((continuous_const.matrix_mul
      (continuous_snd.snd : Continuous fun p : B.SS k r => (Matrix.of p.2.2 : B.Mat k r))).matrix_mul continuous_const)
variable {hA nA hB nB : B.Mat k r}
theorem Tq_Tp (uA : IsUnit hA.det) (vA : IsUnit nA.det) (uB : IsUnit hB.det) (vB : IsUnit nB.det) (p : B.SS k r) :
    Tq hA nA hB nB (Tp hA nA hB nB p) = p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [Tp, Tq, Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only <;> apply Matrix.of.injective <;>
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uA, Matrix.one_mul]
  · rw [← Matrix.mul_assoc hA⁻¹ hA, Matrix.nonsing_inv_mul _ uA, Matrix.one_mul, ← Matrix.mul_assoc nA⁻¹ nA,
      Matrix.nonsing_inv_mul _ vA, Matrix.one_mul, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uB, Matrix.one_mul]
  · rw [← Matrix.mul_assoc hB⁻¹ hB, Matrix.nonsing_inv_mul _ uB, Matrix.one_mul, ← Matrix.mul_assoc nB⁻¹ nB,
      Matrix.nonsing_inv_mul _ vB, Matrix.one_mul, Matrix.mul_one]
theorem Tp_Tq (uA : IsUnit hA.det) (vA : IsUnit nA.det) (uB : IsUnit hB.det) (vB : IsUnit nB.det) (p : B.SS k r) :
    Tp hA nA hB nB (Tq hA nA hB nB p) = p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [Tp, Tq, Equiv.apply_symm_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only <;> apply Matrix.of.injective <;>
    simp only [Equiv.apply_symm_apply, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uA, Matrix.one_mul]
  · rw [← Matrix.mul_assoc nA nA⁻¹, Matrix.mul_nonsing_inv _ vA, Matrix.one_mul, ← Matrix.mul_assoc hA hA⁻¹,
      Matrix.mul_nonsing_inv _ uA, Matrix.one_mul, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uB, Matrix.one_mul]
  · rw [← Matrix.mul_assoc nB nB⁻¹, Matrix.mul_nonsing_inv _ vB, Matrix.one_mul, ← Matrix.mul_assoc hB hB⁻¹,
      Matrix.mul_nonsing_inv _ uB, Matrix.one_mul, Matrix.mul_one]
def Te (uA : IsUnit hA.det) (vA : IsUnit nA.det) (uB : IsUnit hB.det) (vB : IsUnit nB.det) : B.SS k r ≃ᵐ B.SS k r where
  toFun := Tp hA nA hB nB
  invFun := Tq hA nA hB nB
  left_inv := Tq_Tp uA vA uB vB
  right_inv := Tp_Tq uA vA uB vB
  measurable_toFun := (cont_Tp hA nA hB nB).measurable
  measurable_invFun := (cont_Tq hA nA hB nB).measurable
end law
section law2
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
end law2
section alg
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
end alg
section integrand
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
def Cin (hA hB : B.Mat k r) (X : Wq →L[ℂ] Wp) : Wq →L[ℂ] Wp := (S.π hA).comp (X.comp (S.π' hB⁻¹))
end integrand
section lawMain
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
def conjA (hA nA : B.Mat k r) (x : Mt k r) : Mt k r := Matrix.of.symm ((hA * nA)⁻¹ * Matrix.of x * (hA * nA))
end lawMain
section lawFinal
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
def CinL (hA hB : B.Mat k r) : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  (ContinuousLinearMap.compL ℂ Wq Wp Wp (S.π hA)).comp ((ContinuousLinearMap.compL ℂ Wq Wq Wp).flip (S.π' hB⁻¹))
def IndepAt (γ : B.Mat k r) (μR : Measure (Mt k r)) : Prop :=
  ∀ (F : B.Mat k r → (Wq →L[ℂ] Wp)) (θ θ' : B.SS k r → ℝ),
    Formalism.FourierDecayAlt.D.IsNormCut S γ μR θ → Formalism.FourierDecayAlt.D.IsNormCut S γ μR θ' →
    Integrable (fun p => θ p • Formalism.FourierDecayAlt.D.orbIntegrand S γ F p) S.μSS →
    Integrable (fun p => θ' p • Formalism.FourierDecayAlt.D.orbIntegrand S γ F p) S.μSS →
    ∫ p, θ p • Formalism.FourierDecayAlt.D.orbIntegrand S γ F p ∂S.μSS = ∫ p, θ' p • Formalism.FourierDecayAlt.D.orbIntegrand S γ F p ∂S.μSS
end lawFinal
section muRconj
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
end muRconj
section muRconj2
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
end muRconj2
section atPoints
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
end atPoints
section explicit
open Formalism.FourierDecayAlt.P.Dx2.DF
end explicit
section explicit2
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ}
end explicit2
section frameHelpers
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ}
end frameHelpers
section cof
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
end cof
section frameFix
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
end frameFix
section final
open Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
end final
end Formalism.FourierDecayAlt.P.Dx2.VV
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end
section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.Dx2.SL
variable {ph n : ℕ}
def sigP (σ : Equiv.Perm (Fin ph)) : Equiv.Perm (Fin (ph + (n + 1))) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σ Fin.revPerm)).trans finSumFinEquiv
theorem blockPerm_castAdd (σ : Equiv.Perm (Fin ph)) (i : Fin ph) :
    sigP (n := n) σ (Fin.castAdd (n + 1) i) = Fin.castAdd (n + 1) (σ i) := by
  simp [sigP]
theorem blockPerm_natAdd (σ : Equiv.Perm (Fin ph)) (i : Fin (n + 1)) :
    sigP σ (Fin.natAdd ph i) = Fin.natAdd ph (Fin.rev i) := by
  simp [sigP]
theorem blockPerm_symm_castAdd (σ : Equiv.Perm (Fin ph)) (i : Fin ph) :
    (sigP (n := n) σ).symm (Fin.castAdd (n + 1) i) = Fin.castAdd (n + 1) (σ.symm i) := by
  rw [Equiv.symm_apply_eq, blockPerm_castAdd, Equiv.apply_symm_apply]
theorem blockPerm_symm_natAdd (σ : Equiv.Perm (Fin ph)) (i : Fin (n + 1)) :
    (sigP σ).symm (Fin.natAdd ph i) = Fin.natAdd ph (Fin.rev i) := by
  rw [Equiv.symm_apply_eq, blockPerm_natAdd, Fin.rev_rev]
def dP (d : Fin ph → ℂ) (t : ℂ) : Fin (ph + (n + 1)) → ℂ := Fin.addCases d (fun _ => t)
def lwIn (σ : Equiv.Perm (Fin ph)) : U.LW σ ⊕ (Fin (n + 1) × Fin ph) → U.LW (sigP (n := n) σ)
  | Sum.inl q => ⟨(Fin.castAdd (n + 1) q.1.1, Fin.castAdd (n + 1) q.1.2), by
      refine ⟨q.2.1, ?_⟩
      show (sigP (n := n) σ).symm (Fin.castAdd (n + 1) q.1.2) < (sigP σ).symm (Fin.castAdd (n + 1) q.1.1)
      rw [blockPerm_symm_castAdd, blockPerm_symm_castAdd]; exact q.2.2⟩
  | Sum.inr (i, j) => ⟨(Fin.natAdd ph i, Fin.castAdd (n + 1) j), by
      refine ⟨show j.val < ph + i.val by omega, ?_⟩
      show (sigP (n := n) σ).symm (Fin.castAdd (n + 1) j) < (sigP σ).symm (Fin.natAdd ph i)
      rw [blockPerm_symm_castAdd, blockPerm_symm_natAdd]
      show (σ.symm j).val < ph + (Fin.rev i).val
      have := (σ.symm j).isLt; omega⟩
theorem lwIn_bij (σ : Equiv.Perm (Fin ph)) : Function.Bijective (lwIn (n := n) σ) := by
  constructor
  · rintro (⟨⟨a, b⟩, h⟩ | ⟨i, j⟩) (⟨⟨a', b'⟩, h'⟩ | ⟨i', j'⟩) e <;>
      simp only [lwIn, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e
    · have e1 : a = a' := Fin.ext e.1
      have e2 : b = b' := Fin.ext e.2
      subst e1 e2; rfl
    · omega
    · omega
    · have e1 : i = i' := Fin.ext (by omega)
      have e2 : j = j' := Fin.ext e.2
      subst e1 e2; rfl
  · rintro ⟨⟨a, b⟩, hab, hs⟩
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        rw [blockPerm_symm_castAdd, blockPerm_symm_castAdd] at hs
        exact ⟨Sum.inl ⟨(i, j), hab, hs⟩, rfl⟩
      | right j => exfalso; rw [Fin.lt_def] at hab; simp only [Fin.val_natAdd, Fin.val_castAdd] at hab; omega
    | right i =>
      induction b using Fin.addCases with
      | left j => exact ⟨Sum.inr (i, j), rfl⟩
      | right j =>
        exfalso
        rw [blockPerm_symm_natAdd, blockPerm_symm_natAdd, Fin.lt_def] at hs
        rw [Fin.lt_def] at hab
        simp only [Fin.val_natAdd, Fin.val_rev] at hs hab; omega
def lwEquiv (σ : Equiv.Perm (Fin ph)) : U.LW (sigP (n := n) σ) ≃ U.LW σ ⊕ (Fin (n + 1) × Fin ph) :=
  (Equiv.ofBijective _ (lwIn_bij σ)).symm
def utIn : (G.UT ph ⊕ (Fin ph × Fin (n + 1))) ⊕ G.UT (n + 1) → G.UT (ph + (n + 1))
  | Sum.inl (Sum.inl q) => ⟨(Fin.castAdd (n + 1) q.1.1, Fin.castAdd (n + 1) q.1.2), by
      exact q.2⟩
  | Sum.inl (Sum.inr (i, j)) => ⟨(Fin.castAdd (n + 1) i, Fin.natAdd ph j), show i.val < ph + j.val by omega⟩
  | Sum.inr q => ⟨(Fin.natAdd ph q.1.1, Fin.natAdd ph q.1.2), show ph + q.1.1.val < ph + q.1.2.val by
      have : q.1.1.val < q.1.2.val := q.2; omega⟩
theorem utIn_bij : Function.Bijective (utIn (ph := ph) (n := n)) := by
  constructor
  · rintro ((⟨⟨a, b⟩, h⟩ | ⟨i, j⟩) | ⟨⟨a, b⟩, h⟩) ((⟨⟨a', b'⟩, h'⟩ | ⟨i', j'⟩) | ⟨⟨a', b'⟩, h'⟩) e <;>
      simp only [utIn, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e
    all_goals first
      | omega
      | (have e1 : a = a' := Fin.ext (by omega)
         have e2 : b = b' := Fin.ext (by omega)
         subst e1 e2; rfl)
      | (have e1 : i = i' := Fin.ext (by omega)
         have e2 : j = j' := Fin.ext (by omega)
         subst e1 e2; rfl)
  · rintro ⟨⟨a, b⟩, hab⟩
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j => exact ⟨Sum.inl (Sum.inl ⟨(i, j), hab⟩), rfl⟩
      | right j => exact ⟨Sum.inl (Sum.inr (i, j)), rfl⟩
    | right i =>
      induction b using Fin.addCases with
      | left j => exfalso; rw [Fin.lt_def] at hab; simp only [Fin.val_natAdd, Fin.val_castAdd] at hab; omega
      | right j => exact ⟨Sum.inr ⟨(i, j), show i.val < j.val by have : ph + i.val < ph + j.val := hab; omega⟩, rfl⟩
def utEquiv : G.UT (ph + (n + 1)) ≃ (G.UT ph ⊕ (Fin ph × Fin (n + 1))) ⊕ G.UT (n + 1) :=
  (Equiv.ofBijective _ utIn_bij).symm
section blocks
variable {p s : ℕ}
end blocks
section ident
variable (σ : Equiv.Perm (Fin ph)) (d : Fin ph → ℂ) (t : ℂ)
def v1 (v : U.LW (sigP (n := n) σ) → ℂ) : U.LW σ → ℂ := fun q => v (lwIn σ (Sum.inl q))
def Am (v : U.LW (sigP (n := n) σ) → ℂ) : Matrix (Fin (n + 1)) (Fin ph) ℂ := Matrix.of fun i j => v (lwIn σ (Sum.inr (i, j)))
def u1 (u : G.UT (ph + (n + 1)) → ℂ) : G.UT ph → ℂ := fun q => u (utIn (Sum.inl (Sum.inl q)))
def Bm (u : G.UT (ph + (n + 1)) → ℂ) : Matrix (Fin ph) (Fin (n + 1)) ℂ := Matrix.of fun i j => u (utIn (Sum.inl (Sum.inr (i, j))))
def u2 (u : G.UT (ph + (n + 1)) → ℂ) : G.UT (n + 1) → ℂ := fun q => u (utIn (Sum.inr q))
def aN (v : U.LW (sigP (n := n) σ) → ℂ) : Matrix (Fin (n + 1)) (Fin ph) ℂ :=
  G.wMat (n + 1) * Am σ v * (U.lowW σ (v1 σ v))⁻¹ * (U.wP σ)⁻¹
def bN (u : G.UT (ph + (n + 1)) → ℂ) : Matrix (Fin ph) (Fin (n + 1)) ℂ := (G.upper (u1 u))⁻¹ * Bm u
theorem isUnit_low (v : U.LW σ → ℂ) : IsUnit (U.lowW σ v).det := by rw [Ux3.det_lowW]; exact isUnit_one
theorem isUnit_up {m : ℕ} (u : G.UT m → ℂ) : IsUnit (G.upper u).det := by rw [Ux3.det_upper]; exact isUnit_one
theorem isUnit_wP {m : ℕ} (τ : Equiv.Perm (Fin m)) : IsUnit (U.wP τ).det :=
  Matrix.isUnit_det_of_right_inverse (Ux2.permutationMatrix_mul_symm τ)
end ident
section chars
variable (σ : Equiv.Perm (Fin ph))
end chars
section meas
end meas
section shear
end shear
section chain
variable {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
def swap4 : (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  MeasurableEquiv.prodAssoc.trans <| (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α)
    ((MeasurableEquiv.prodAssoc.symm.trans (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl δ))).trans MeasurableEquiv.prodAssoc)).trans MeasurableEquiv.prodAssoc.symm
def dropE (T Y : Type) [MeasurableSpace T] [MeasurableSpace Y] [Unique T] : T × Y ≃ᵐ Y where
  toFun p := p.2
  invFun y := (default, y)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv y := rfl
  measurable_toFun := measurable_snd
  measurable_invFun := measurable_const.prodMk measurable_id
def reE {ι κ X : Type} [MeasurableSpace X] (e : ι ≃ κ) : (κ → X) ≃ᵐ (ι → X) where
  toFun y i := y (e i)
  invFun y k := y (e.symm k)
  left_inv y := by funext k; simp
  right_inv y := by funext i; simp
  measurable_toFun := measurable_pi_lambda _ (fun i => measurable_pi_apply (e i))
  measurable_invFun := measurable_pi_lambda _ (fun k => measurable_pi_apply (e.symm k))
end chain
section shearE
variable (σ : Equiv.Perm (Fin ph))
theorem cont_lowW : Continuous (U.lowW σ) := by
  unfold U.lowW
  refine continuous_const.add ?_
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun v : U.LW σ → ℂ => if h : b < a ∧ σ.symm b < σ.symm a then v ⟨(a, b), h⟩ else 0
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const
theorem cont_upper {m : ℕ} : Continuous (G.upper (d := m)) := by
  unfold G.upper G.strictUpper
  refine continuous_const.add ?_
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun v : G.UT m → ℂ => if h : a < b then v ⟨(a, b), h⟩ else 0
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const
theorem inv_adj {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (h : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]
def shF (x : (U.LW σ → ℂ) × (G.UT ph → ℂ)) (y : (Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) :
    (Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ) :=
  (Matrix.of.symm (G.wMat (n + 1) * Matrix.of y.1 * ((U.lowW σ x.1)⁻¹ * (U.wP σ)⁻¹)),
   Matrix.of.symm ((G.upper x.2)⁻¹ * Matrix.of y.2))
def shG (x : (U.LW σ → ℂ) × (G.UT ph → ℂ)) (y : (Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) :
    (Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ) :=
  (Matrix.of.symm (G.wMat (n + 1) * Matrix.of y.1 * (U.wP σ * U.lowW σ x.1)),
   Matrix.of.symm (G.upper x.2 * Matrix.of y.2))
theorem shG_shF (x) (y : (Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) : shG σ x (shF σ x y) = y := by
  have hL := Matrix.nonsing_inv_mul _ (isUnit_low σ x.1)
  have hW := Matrix.nonsing_inv_mul _ (isUnit_wP σ)
  have hU := Matrix.mul_nonsing_inv _ (isUnit_up x.2)
  ext1
  · simp only [shG, shF, Equiv.apply_symm_apply]
    apply (Matrix.of).symm.injective.eq_iff.mpr
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (G.wMat (n + 1)) (G.wMat (n + 1)), Ux3.wMat_mul_self, Matrix.one_mul]
    rw [← Matrix.mul_assoc (U.wP σ)⁻¹ (U.wP σ), hW, Matrix.one_mul, hL, Matrix.mul_one]; rfl
  · simp only [shG, shF, Equiv.apply_symm_apply]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]; rfl
theorem shF_shG (x) (y : (Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) : shF σ x (shG σ x y) = y := by
  have hL := Matrix.mul_nonsing_inv _ (isUnit_low σ x.1)
  have hW := Matrix.mul_nonsing_inv _ (isUnit_wP σ)
  have hU := Matrix.nonsing_inv_mul _ (isUnit_up x.2)
  ext1
  · simp only [shG, shF, Equiv.apply_symm_apply]
    apply (Matrix.of).symm.injective.eq_iff.mpr
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (G.wMat (n + 1)) (G.wMat (n + 1)), Ux3.wMat_mul_self, Matrix.one_mul]
    rw [← Matrix.mul_assoc (U.lowW σ x.1) (U.lowW σ x.1)⁻¹, hL, Matrix.one_mul, hW, Matrix.mul_one]; rfl
  · simp only [shG, shF, Equiv.apply_symm_apply]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]; rfl
theorem cont_shF : Continuous (fun p : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) ×
    ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) => shF σ p.1 p.2) := by
  have e : (fun p : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) ×
      ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) => shF σ p.1 p.2) =
      fun p => (Matrix.of.symm (G.wMat (n + 1) * Matrix.of p.2.1 * ((U.lowW σ p.1.1).adjugate * (U.wP σ)⁻¹)),
        Matrix.of.symm ((G.upper p.1.2).adjugate * Matrix.of p.2.2)) := by
    funext p
    simp only [shF, inv_adj _ (Ux3.det_lowW σ p.1.1), inv_adj _ (Ux3.det_upper p.1.2)]
  rw [e]
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.matrix_mul (continuous_snd.fst : Continuous fun p : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) ×
      ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) => (Matrix.of p.2.1 : Matrix _ _ ℂ))).matrix_mul
      (((cont_lowW σ).comp continuous_fst.fst).matrix_adjugate.matrix_mul continuous_const)
  · exact ((cont_upper.comp continuous_fst.snd).matrix_adjugate).matrix_mul
      (continuous_snd.snd : Continuous fun p : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) ×
      ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) => (Matrix.of p.2.2 : Matrix _ _ ℂ))
theorem cont_shG : Continuous (fun p : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) ×
    ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) => shG σ p.1 p.2) := by
  refine Continuous.prodMk ?_ ?_
  · exact (continuous_const.matrix_mul (continuous_snd.fst : Continuous fun p : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) ×
      ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) => (Matrix.of p.2.1 : Matrix _ _ ℂ))).matrix_mul
      (continuous_const.matrix_mul ((cont_lowW σ).comp continuous_fst.fst))
  · exact (cont_upper.comp continuous_fst.snd).matrix_mul
      (continuous_snd.snd : Continuous fun p : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) ×
      ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) => (Matrix.of p.2.2 : Matrix _ _ ℂ))
def shearE : ((U.LW σ → ℂ) × (G.UT ph → ℂ)) × ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) ≃ᵐ
    ((U.LW σ → ℂ) × (G.UT ph → ℂ)) × ((Fin (n + 1) → Fin ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) where
  toFun p := (p.1, shF σ p.1 p.2)
  invFun p := (p.1, shG σ p.1 p.2)
  left_inv p := by simp only [shG_shF]
  right_inv p := by simp only [shF_shG]
  measurable_toFun := measurable_fst.prodMk (cont_shF σ).measurable
  measurable_invFun := measurable_fst.prodMk (cont_shG σ).measurable
end shearE
section split
variable (σ : Equiv.Perm (Fin ph))
def lwSplit : (U.LW (sigP (n := n) σ) → ℂ) ≃ᵐ (U.LW σ → ℂ) × (Fin (n + 1) → Fin ph → ℂ) :=
  (reE (X := ℂ) (lwEquiv (n := n) σ).symm).trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.curry (Fin (n + 1)) (Fin ph) ℂ)))
def utSplit : (G.UT (ph + (n + 1)) → ℂ) ≃ᵐ ((G.UT ph → ℂ) × (Fin ph → Fin (n + 1) → ℂ)) × (G.UT (n + 1) → ℂ) :=
  (reE (X := ℂ) (utEquiv (ph := ph) (n := n)).symm).trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
    (MeasurableEquiv.prodCongr ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℂ)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.curry (Fin ph) (Fin (n + 1)) ℂ)))
      (MeasurableEquiv.refl _)))
end split
section xi
variable (σ : Equiv.Perm (Fin ph))
instance isProbabilityMeasure_pi_fin_zero {X : Type} [MeasureSpace X] : IsProbabilityMeasure (volume : Measure (Fin 0 → X)) := by
  rw [volume_pi, Measure.pi_of_empty]; infer_instance
instance uniqueT (P : ℕ) : Unique ((Fin 0 → Fin P → ℂ) × (Fin P → Fin 0 → ℂ)) where
  default := (fun i => i.elim0, fun _ i => i.elim0)
  uniq p := Prod.ext (funext fun i => i.elim0) (funext fun _ => funext fun i => i.elim0)
def xiE : U.XiH (ph + (n + 1)) 0 (sigP σ) ≃ᵐ U.XiH ph (n + 1) σ × (G.UT (n + 1) → ℂ) :=
  (dropE ((Fin 0 → Fin (ph + (n + 1)) → ℂ) × (Fin (ph + (n + 1)) → Fin 0 → ℂ)) _).trans
    ((MeasurableEquiv.prodCongr (lwSplit σ) utSplit).trans (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodCongr swap4 (MeasurableEquiv.refl _)).trans
        ((MeasurableEquiv.prodCongr (shearE σ) (MeasurableEquiv.refl _)).trans
          (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))))))
end xi
section core
end core
section main
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end main
section wrap
end wrap
section final
end final
end Formalism.FourierDecayAlt.P.Dx2.SL
end
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


