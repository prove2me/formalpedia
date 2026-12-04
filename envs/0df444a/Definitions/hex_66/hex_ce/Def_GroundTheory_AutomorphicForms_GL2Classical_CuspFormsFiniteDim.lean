-- Prove2me | Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
-- name    : GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:58:14.776063+00:00
-- url     : https://prove2.me/theorems/66ce45cd-d08a-5b06-95e8-b5771dd259fb
-- title:
--   Cusp Forms Finite Dim
-- statement:
--   Definitions and structural lemmas for Cusp Forms Finite Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspFormsFiniteDim.lean

import Mathlib
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_0a.hex_57.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeCusp
import Theorems.hex_8b.hex_d5.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeModular
import Theorems.hex_65.hex_1b.Thm_GroundTheory_Automorphic_GL2Classical_hasSum_qExpansion_cusp
import Theorems.hex_bf.hex_15.Thm_GroundTheory_Automorphic_GL2Classical_isBoundedAtImInfty_slash_toReal
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_9d.hex_2c.Thm_GroundTheory_Automorphic_GL2Classical_qExpansion_coeff_eq_of_hasSum
import Theorems.hex_16.hex_af.Thm_GroundTheory_Automorphic_GL2Classical_toReal_mapGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_dc.hex_58.Thm_GroundTheory_Automorphic_HarishChandra_U_induction
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_24.hex_2e.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_left
import Theorems.hex_4f.hex_4f.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_right
import Theorems.hex_08.hex_45.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraEquiv_apply
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_d1.hex_8e.Thm_GroundTheory_Global_Modulus_quotientMapCongruenceEquiv_mk
import Theorems.hex_9b.hex_99.Thm_GroundTheory_Global_Modulus_rayClassGroupEquiv_of_real_eq_univ_mk
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_4d.hex_36.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeCusp
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_heckeModular
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_left
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_right
attribute [local simp] GroundTheory.Automorphic.HarishChandra.harishChandraEquiv_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.Modulus.quotientMapCongruenceEquiv_mk
attribute [local simp] GroundTheory.Global.Modulus.rayClassGroupEquiv_of_real_eq_univ_mk
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
local notation "𝕢₁" => Function.Periodic.qParam 1
variable {N : ℕ} [NeZero N] {k : ℤ}
theorem norm_qParam_one (τ : ℍ) : ‖𝕢₁ (τ : ℂ)‖ = Real.exp (-2 * π * τ.im) := by
  rw [Function.Periodic.norm_qParam]
  simp
theorem exists_norm_le_exp_of_coeff_eq_zero (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (B : ℕ)
    (hB : ∀ n ≤ B, (qExpansion 1 f).coeff n = 0) :
    ∃ C, ∀ τ : ℍ, 1 ≤ τ.im → ‖f τ‖ ≤ C * Real.exp (-2 * π * (B + 1) * τ.im) := by
  set a : ℕ → ℂ := fun m => (qExpansion 1 f).coeff m
  set τ₀ : ℍ := ⟨I / 2, by simp⟩
  have h0 := hasSum_qExpansion_cusp f τ₀
  obtain ⟨M0, hM0⟩ := (h0.summable.tendsto_atTop_zero.norm).bddAbove_range
  have hq0 : ‖𝕢₁ (τ₀ : ℂ)‖ = Real.exp (-π) := by
    rw [norm_qParam_one]
    congr 1
    simp [τ₀, UpperHalfPlane.im]
    ring
  have ha : ∀ m : ℕ, ‖a m‖ ≤ M0 * Real.exp (π * m) := by
    intro m
    have hm := hM0 ⟨m, rfl⟩
    simp only at hm
    rw [norm_mul, norm_pow, hq0, ← Real.exp_nat_mul] at hm
    have e : ‖a m‖ = ‖a m‖ * Real.exp (m * -π) * Real.exp (π * m) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  refine ⟨M0 * Real.exp (π * (B + 1)) * (1 - Real.exp (-π))⁻¹, fun τ hτ => ?_⟩
  have hs := hasSum_qExpansion_cusp f τ
  rw [← hasSum_nat_add_iff' (B + 1)] at hs
  have hzero : ∑ i ∈ Finset.range (B + 1), a i * 𝕢₁ (τ : ℂ) ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      simp only [a]
      rw [hB i (by omega), zero_mul]
  rw [hzero, sub_zero] at hs
  set r := ‖𝕢₁ (τ : ℂ)‖ with hrdef
  have hr : r = Real.exp (-2 * π * τ.im) := norm_qParam_one τ
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ Real.exp (-2 * π) := by
    rw [hr]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hg : HasSum (fun m : ℕ => M0 * Real.exp (π * (B + 1)) * r ^ (B + 1) * Real.exp (-π) ^ m)
      (M0 * Real.exp (π * (B + 1)) * r ^ (B + 1) * (1 - Real.exp (-π))⁻¹) :=
    (hasSum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos]))).mul_left _
  have hle := hs.norm_le_of_bounded hg (fun m => by
    rw [norm_mul, norm_pow, ← hrdef, pow_add]
    have h1 : r ^ m ≤ Real.exp (-2 * π) ^ m := pow_le_pow_left₀ hr0 hr1 m
    have h2 := ha (m + (B + 1))
    have e1 : Real.exp (-2 * π) ^ m * Real.exp (π * ((m + (B + 1) : ℕ) : ℝ)) =
        Real.exp (π * (B + 1)) * Real.exp (-π) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hM0' : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 ⟨0, rfl⟩)
    calc ‖a (m + (B + 1))‖ * (r ^ m * r ^ (B + 1))
        ≤ (M0 * Real.exp (π * ((m + (B + 1) : ℕ) : ℝ))) * (Real.exp (-2 * π) ^ m * r ^ (B + 1)) := by
          gcongr
      _ = M0 * Real.exp (π * (B + 1)) * r ^ (B + 1) * Real.exp (-π) ^ m := by
          linear_combination (M0 * r ^ (B + 1)) * e1)
  calc ‖f τ‖ ≤ M0 * Real.exp (π * (B + 1)) * r ^ (B + 1) * (1 - Real.exp (-π))⁻¹ := hle
    _ = M0 * Real.exp (π * (B + 1)) * (1 - Real.exp (-π))⁻¹ * Real.exp (-2 * π * (B + 1) * τ.im) := by
      rw [hr, ← Real.exp_nat_mul]
      push_cast
      ring_nf
variable (N k) in

def sturmBoundGamma0 : ℕ :=
  (k * Nat.card (𝒮ℒ ⧸ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat / 12
theorem isBoundedAtImInfty_quotientFunc (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (q : 𝒮ℒ ⧸ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :
    IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f q) := by
  induction q using Quotient.inductionOn with
  | h h =>
    obtain ⟨σ, hσ⟩ := h.2
    rw [SlashInvariantForm.quotientFunc_mk]
    have e : ((h : GL (Fin 2) ℝ))⁻¹ = toReal (Matrix.SpecialLinearGroup.mapGL ℚ σ⁻¹) := by
      rw [toReal_mapGL, map_inv, hσ]
    rw [e]
    exact isBoundedAtImInfty_slash_toReal (CuspForm.toModularFormₗ f) _
theorem eq_zero_of_coeff_le_sturmBound (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hB : ∀ n ≤ sturmBoundGamma0 N k, (qExpansion 1 f).coeff n = 0) : f = 0 := by
  classical
  set B := sturmBoundGamma0 N k
  obtain ⟨C, hC⟩ := exists_norm_le_exp_of_coeff_eq_zero f B hB
  set Q := 𝒮ℒ ⧸ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ
  set F := ModularForm.norm 𝒮ℒ f
  let : Fintype Q := Fintype.ofFinite Q
  set q₀ : Q := ⟦1⟧

  have hR : IsBoundedAtImInfty (∏ q ∈ Finset.univ.erase q₀, SlashInvariantForm.quotientFunc f q) := by
    rw [IsBoundedAtImInfty, BoundedAtFilter,
      show (1 : ℍ → ℝ) = (fun _ => ∏ _q ∈ Finset.univ.erase q₀, (1 : ℝ)) by ext; simp, Finset.prod_fn]
    exact Asymptotics.IsBigO.finsetProd fun q _ => isBoundedAtImInfty_quotientFunc f q
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.1 hR
  have hF : ∀ τ : ℍ, F τ = f τ * (∏ q ∈ Finset.univ.erase q₀, SlashInvariantForm.quotientFunc f q) τ := by
    intro τ
    rw [ModularForm.coe_norm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀), Pi.mul_apply,
      SlashInvariantForm.quotientFunc_mk, OneMemClass.coe_one, inv_one, SlashAction.slash_one]
  have hcoeff : ∀ n ≤ B, (qExpansion 1 F).coeff n = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < ‖(qExpansion 1 F).coeff n‖ := norm_pos_iff.2 hne
    set K := |C| * |M| + 1

    have hbound : ∀ t : ℝ, max 1 A ≤ t → ‖(qExpansion 1 F).coeff n‖ ≤ K * Real.exp (-2 * π * t) := by
      intro t ht
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have htA : A ≤ t := le_trans (le_max_right _ _) ht
      have ht0 : 0 < t := by linarith
      rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral (f := F) one_pos one_mem_strictPeriods_SL n ht0]
      simp only [Complex.ofReal_one, div_one, one_mul]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * Real.exp (-2 * π * t))
        fun u _ => ?_).trans (by simp)
      set τ : ℍ := ⟨u + t * I, by simpa using ht0⟩
      have him : τ.im = t := by simp [τ, UpperHalfPlane.im]
      have h1 := hC τ (by rw [him]; exact ht1)
      have h2 := hMA τ (by rw [him]; exact htA)
      have hq : ‖1 / 𝕢₁ ((u : ℂ) + t * I) ^ n‖ = Real.exp (2 * π * n * t) := by
        rw [norm_div, norm_one, norm_pow, Function.Periodic.norm_qParam, ← Real.exp_nat_mul, one_div,
          ← Real.exp_neg]
        congr 1
        simp
        ring
      change ‖1 / 𝕢₁ ((u : ℂ) + t * I) ^ n * F τ‖ ≤ _
      rw [norm_mul, hq, hF τ, norm_mul, him] at *
      rw [him] at h1
      have hnB : (n : ℝ) ≤ B := by exact_mod_cast hn
      calc Real.exp (2 * π * n * t) * (‖f τ‖ * ‖(∏ q ∈ Finset.univ.erase q₀,
              SlashInvariantForm.quotientFunc f q) τ‖)
          ≤ Real.exp (2 * π * n * t) * ((|C| * Real.exp (-2 * π * (B + 1) * t)) * |M|) := by
            gcongr
            · exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
            · exact h2.trans (le_abs_self M)
        _ = |C| * |M| * (Real.exp (2 * π * n * t) * Real.exp (-2 * π * (B + 1) * t)) := by ring
        _ ≤ |C| * |M| * Real.exp (-2 * π * t) := by
            gcongr
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have key : 2 * π * n * t + -2 * π * (B + 1) * t = -2 * π * t + 2 * π * t * (n - B) := by ring
            rw [key]
            have : 2 * π * t * ((n : ℝ) - B) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            linarith
        _ ≤ K * Real.exp (-2 * π * t) := by
            gcongr
            linarith

    have htend : Tendsto (fun t : ℝ => K * Real.exp (-2 * π * t)) atTop (nhds 0) := by
      have : Tendsto (fun t : ℝ => -2 * π * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul K
    obtain ⟨t, ht⟩ := ((htend.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop (max 1 A))).exists
    exact absurd (hbound t ht.2) (not_le.2 ht.1)
  have hFo : ((B : ℕ) : ℕ∞) < (qExpansion 1 F).order := by
    refine lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self B) (PowerSeries.nat_le_order _ (B + 1) ?_)
    intro i hi
    exact hcoeff i (by omega)
  have hF0 : F = 0 := ModularForm.sturm_bound_levelOne hFo
  have := (ModularForm.norm_eq_zero_iff 𝒮ℒ f).1 hF0
  exact DFunLike.coe_injective (by rw [this]; rfl)
def firstCoeffs (B : ℕ) : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k →ₗ[ℂ] (Fin (B + 1) → ℂ) where
  toFun f i := (qExpansion 1 f).coeff i
  map_add' f g := by
    funext i
    refine qExpansion_coeff_eq_of_hasSum (f + g)
      (b := fun m => (qExpansion 1 f).coeff m + (qExpansion 1 g).coeff m) (fun τ => ?_) i
    have := (hasSum_qExpansion_cusp f τ).add (hasSum_qExpansion_cusp g τ)
    simp only [← add_mul] at this
    exact this
  map_smul' c f := by
    funext i
    refine qExpansion_coeff_eq_of_hasSum (c • f)
      (b := fun m => c * (qExpansion 1 f).coeff m) (fun τ => ?_) i
    have := (hasSum_qExpansion_cusp f τ).mul_left c
    simp only [← mul_assoc] at this
    exact this
instance finiteDimensional_cuspForm : FiniteDimensional ℂ (CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) := by
  refine Module.Finite.of_injective (firstCoeffs (N := N) (k := k) (sturmBoundGamma0 N k)) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  refine eq_zero_of_coeff_le_sturmBound f fun n hn => ?_
  have := congrFun hf ⟨n, by omega⟩
  exact this
end GL2Classical
end
end GroundTheory.Automorphic


