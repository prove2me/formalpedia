-- Prove2me | Definitions.hex_15.hex_60.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
-- name    : GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeHaar
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:17:12.459132+00:00
-- url     : https://prove2.me/theorems/1560c53b-016f-572b-8ee3-f7c8566a4697
-- title:
--   Swm Cone Haar
-- statement:
--   Definitions and structural lemmas for Swm Cone Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/SwmConeHaar.lean

import Mathlib
import Definitions.hex_39.hex_39.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_SwmConeStatements
import Definitions.hex_2e.hex_0f.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_InstSecondCountableTopologyFrameSp
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Definitions.hex_b4.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_ContinuousFramePairLeft
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_44.hex_b2.Thm_GroundTheory_Automorphic_Anisotropic_conjBase_conjBase
import Theorems.hex_19.hex_75.Thm_GroundTheory_Automorphic_Anisotropic_rmatHom_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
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
import Theorems.hex_a6.hex_e8.Thm_GroundTheory_Automorphic_RightCosetSpace_conjOrbitFun_mk
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_42.hex_7a.Thm_GroundTheory_Automorphic_add_conj
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_08.hex_10.Thm_GroundTheory_Automorphic_conjBase_smul
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_30.hex_74.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_cT_962feec80f14
import Theorems.hex_ec.hex_99.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_mul_28f9563b1483
import Theorems.hex_de.hex_a4.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_one_8025f7b926c8
import Theorems.hex_1d.hex_36.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_conjBase_b8c4500f5bdf
import Theorems.hex_a6.hex_f8.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_smul_d60494396f47
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Anisotropic.rmatHom_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.conjOrbitFun_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace GroundTheory.Heights₂.Theta
namespace SwmCone
open MeasureTheory Topology Filter Matrix TensorProduct GroundTheory.Automorphic IsoFrames
open scoped ENNReal NNReal
attribute [local instance] IsoFrames.scTop finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
section Linear
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
instance instModuleFrameSpSwmCone : Module R (FrameSp K E R ι n) :=
  inferInstanceAs (Module R (ι → Fin n → R ⊗[K] E))
instance instIsModuleTopologyFrameSpSwmCone : IsModuleTopology R (FrameSp K E R ι n) :=
  inferInstanceAs (IsModuleTopology R (ι → Fin n → R ⊗[K] E))
instance instFiniteDimensionalFrameSpSwmCone : FiniteDimensional R (FrameSp K E R ι n) :=
  inferInstanceAs (Module.Finite R (ι → Fin n → R ⊗[K] E))
variable (K E R ι n) in

def frameMulLinA (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) :
    (ι → Fin n → R ⊗[K] E) →ₗ[R ⊗[K] E] (ι → Fin n → R ⊗[K] E) :=
  LinearMap.pi fun i ↦ (Matrix.toLin' gᵀ).comp (LinearMap.proj i)
theorem frameMulLinA_apply (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) (X : ι → Fin n → R ⊗[K] E) :
    frameMulLinA K E R ι n g X = (Matrix.of X * g : Matrix ι (Fin n) (R ⊗[K] E)) := by
  ext i j
  simp only [frameMulLinA, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Matrix.toLin'_apply]
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rfl
variable (K E R ι n) in

def frameMulLin (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) :
    FrameSp K E R ι n →ₗ[R] FrameSp K E R ι n :=
  (frameMulLinA K E R ι n g).restrictScalars R
theorem frameMulLin_apply (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) (X : FrameSp K E R ι n) :
    frameMulLin K E R ι n g X = frameMul X g :=
  frameMulLinA_apply g X
end Linear
section Modulus
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable [Algebra K F]
end Modulus
section FrameMul
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
theorem frameMul_frameMul (X : FrameSp K E R ι n) (g h : Matrix (Fin n) (Fin n) (R ⊗[K] E)) :
    frameMul (frameMul X g) h = frameMul X (g * h) :=
  Matrix.mul_assoc (X : Matrix ι (Fin n) (R ⊗[K] E)) g h
theorem frameMul_one (X : FrameSp K E R ι n) : frameMul X 1 = X :=
  Matrix.mul_one (X : Matrix ι (Fin n) (R ⊗[K] E))
variable (K E R ι n) in

def frameMulLinEquiv (g : GL (Fin n) (R ⊗[K] E)) : FrameSp K E R ι n ≃ₗ[R] FrameSp K E R ι n :=
  { frameMulLin K E R ι n (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) with
    invFun := frameMulLin K E R ι n ((g⁻¹ : GL (Fin n) (R ⊗[K] E)) : Matrix (Fin n) (Fin n) (R ⊗[K] E))
    left_inv := fun X ↦ by
      show frameMulLin K E R ι n _ (frameMulLin K E R ι n _ X) = X
      rw [frameMulLin_apply, frameMulLin_apply, frameMul_frameMul, Units.mul_inv, frameMul_one]
    right_inv := fun X ↦ by
      show frameMulLin K E R ι n _ (frameMulLin K E R ι n _ X) = X
      rw [frameMulLin_apply, frameMulLin_apply, frameMul_frameMul, Units.inv_mul, frameMul_one] }
variable (K E R ι n) in

def frameMulHom (g : GL (Fin n) (R ⊗[K] E)) : FrameSp K E R ι n ≃ₜ+ FrameSp K E R ι n :=
  { (frameMulLinEquiv K E R ι n g).toAddEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap
      (frameMulLinEquiv K E R ι n g).toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap
      (frameMulLinEquiv K E R ι n g).symm.toLinearMap }
@[simp]
theorem frameMulHom_apply (g : GL (Fin n) (R ⊗[K] E)) (X : FrameSp K E R ι n) :
    frameMulHom K E R ι n g X = frameMul X (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) :=
  frameMulLin_apply _ X
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
end FrameMul
section FrameSMul
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
def transposePi (S : Type*) [CommRing S] (m κ : Type*) :
    (m → κ → S) ≃ₗ[S] (κ → m → S) where
  toFun X j i := X i j
  invFun Y i j := Y j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def rowMulLinA {S : Type*} [CommRing S] (m : Type*) {κ : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] (g : Matrix κ κ S) : (m → κ → S) →ₗ[S] (m → κ → S) :=
  LinearMap.pi fun i ↦ (Matrix.toLin' gᵀ).comp (LinearMap.proj i)
theorem rowMulLinA_apply {S : Type*} [CommRing S] {m κ : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] (g : Matrix κ κ S) (X : m → κ → S) :
    rowMulLinA m g X = (Matrix.of X * g : Matrix m κ S) := by
  ext i j
  simp only [rowMulLinA, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    Matrix.toLin'_apply]
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rfl
def colMulLinA {S : Type*} [CommRing S] {m : Type*} (κ : Type*) [Fintype m] [DecidableEq m]
    [Fintype κ] (h : Matrix m m S) : (m → κ → S) →ₗ[S] (m → κ → S) :=
  ((transposePi S m κ).symm.toLinearMap.comp (rowMulLinA κ hᵀ)).comp
    (transposePi S m κ).toLinearMap
theorem colMulLinA_apply {S : Type*} [CommRing S] {m κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype κ] (h : Matrix m m S) (X : m → κ → S) :
    colMulLinA κ h X = (h * Matrix.of X : Matrix m κ S) := by
  ext i j
  simp only [colMulLinA, LinearMap.comp_apply, LinearEquiv.coe_coe, rowMulLinA_apply]
  show (Matrix.of (fun j i ↦ X i j) * hᵀ) j i = (h * Matrix.of X) i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
variable (K E R ι n) in

def frameSMulLin (h : Matrix ι ι (R ⊗[K] E)) : FrameSp K E R ι n →ₗ[R] FrameSp K E R ι n :=
  (colMulLinA (Fin n) h).restrictScalars R
theorem frameSMulLin_apply (h : Matrix ι ι (R ⊗[K] E)) (X : FrameSp K E R ι n) :
    frameSMulLin K E R ι n h X = frameSMul h X :=
  colMulLinA_apply h X
theorem frameSMul_frameSMul (h h' : Matrix ι ι (R ⊗[K] E)) (X : FrameSp K E R ι n) :
    frameSMul h (frameSMul h' X) = frameSMul (h * h') X :=
  (Matrix.mul_assoc h h' (X : Matrix ι (Fin n) (R ⊗[K] E))).symm
theorem frameSMul_one (X : FrameSp K E R ι n) : frameSMul (1 : Matrix ι ι (R ⊗[K] E)) X = X :=
  Matrix.one_mul (X : Matrix ι (Fin n) (R ⊗[K] E))
variable (K E R ι n) in

def frameSMulLinEquiv (h : GL ι (R ⊗[K] E)) : FrameSp K E R ι n ≃ₗ[R] FrameSp K E R ι n :=
  { frameSMulLin K E R ι n (h : Matrix ι ι (R ⊗[K] E)) with
    invFun := frameSMulLin K E R ι n ((h⁻¹ : GL ι (R ⊗[K] E)) : Matrix ι ι (R ⊗[K] E))
    left_inv := fun X ↦ by
      show frameSMulLin K E R ι n _ (frameSMulLin K E R ι n _ X) = X
      rw [frameSMulLin_apply, frameSMulLin_apply, frameSMul_frameSMul, Units.inv_mul, frameSMul_one]
    right_inv := fun X ↦ by
      show frameSMulLin K E R ι n _ (frameSMulLin K E R ι n _ X) = X
      rw [frameSMulLin_apply, frameSMulLin_apply, frameSMul_frameSMul, Units.mul_inv, frameSMul_one] }
variable (K E R ι n) in

def frameSMulHom (h : GL ι (R ⊗[K] E)) : FrameSp K E R ι n ≃ₜ+ FrameSp K E R ι n :=
  { (frameSMulLinEquiv K E R ι n h).toAddEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap
      (frameSMulLinEquiv K E R ι n h).toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap
      (frameSMulLinEquiv K E R ι n h).symm.toLinearMap }
@[simp]
theorem frameSMulHom_apply (h : GL ι (R ⊗[K] E)) (X : FrameSp K E R ι n) :
    frameSMulHom K E R ι n h X = frameSMul (h : Matrix ι ι (R ⊗[K] E)) X :=
  frameSMulLin_apply _ X
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
end FrameSMul
section Unitary
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable (K E R) in

def conjBaseAlgEquiv : (R ⊗[K] E) ≃ₐ[R] (R ⊗[K] E) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) (conj K E)
variable [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R]
end Unitary
section Gram
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
end Gram
section UnitaryHaar
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
end UnitaryHaar
section Congr
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {n : ℕ}
theorem cTr_mul {l m k : Type*} [Fintype m] (M : Matrix l m (R ⊗[K] E)) (N : Matrix m k (R ⊗[K] E)) :
    cTr K E R (M * N) = cTr K E R N * cTr K E R M :=
  Chart.cT_mul M N
theorem cTr_cTr {l m : Type*} (M : Matrix l m (R ⊗[K] E)) : cTr K E R (cTr K E R M) = M :=
  Chart.cT_cT M
theorem cTr_one {m : Type*} [DecidableEq m] : cTr K E R (1 : Matrix m m (R ⊗[K] E)) = 1 :=
  Chart.cT_one
theorem HermSp.cTr_mat (S : HermSp K E R n) : cTr K E R S.mat = S.mat := S.2
theorem HermSp.ext' {S S' : HermSp K E R n} (h : S.mat = S'.mat) : S = S' := Subtype.ext h
theorem congr_mem (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) (S : HermSp K E R n) :
    cTr K E R g * S.mat * g ∈ hermSub K E R n := by
  show cTr K E R (cTr K E R g * S.mat * g) = cTr K E R g * S.mat * g
  rw [cTr_mul, cTr_mul, cTr_cTr, HermSp.cTr_mat, Matrix.mul_assoc]
def congrPt (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) (S : HermSp K E R n) : HermSp K E R n :=
  ⟨cTr K E R g * S.mat * g, congr_mem g S⟩
@[simp]
theorem congrPt_mat (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) (S : HermSp K E R n) :
    (congrPt g S).mat = cTr K E R g * S.mat * g := rfl
theorem congrPt_congrPt (g h : Matrix (Fin n) (Fin n) (R ⊗[K] E)) (S : HermSp K E R n) :
    congrPt g (congrPt h S) = congrPt (h * g) S := by
  refine HermSp.ext' ?_
  simp only [congrPt_mat, cTr_mul, Matrix.mul_assoc]
theorem congrPt_one (S : HermSp K E R n) : congrPt 1 S = S := by
  refine HermSp.ext' ?_
  simp only [congrPt_mat, cTr_one, Matrix.one_mul, Matrix.mul_one]
theorem congrPt_add (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) (S S' : HermSp K E R n) :
    congrPt g (S + S') = congrPt g S + congrPt g S' := by
  refine HermSp.ext' ?_
  show cTr K E R g * (S.mat + S'.mat) * g = cTr K E R g * S.mat * g + cTr K E R g * S'.mat * g
  rw [Matrix.mul_add, Matrix.add_mul]
theorem continuous_congrPt (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) :
    Continuous (congrPt (K := K) (E := E) (R := R) g) :=
  have hc : Continuous (fun S : HermSp K E R n ↦ S.mat) := continuous_induced_dom
  continuous_induced_rng.2 ((continuous_const.matrix_mul hc).matrix_mul continuous_const)
variable (K E R n) in

def congrHom (g : GL (Fin n) (R ⊗[K] E)) : HermSp K E R n ≃ₜ+ HermSp K E R n where
  toFun := congrPt (g : Matrix (Fin n) (Fin n) (R ⊗[K] E))
  invFun := congrPt ((g⁻¹ : GL (Fin n) (R ⊗[K] E)) : Matrix (Fin n) (Fin n) (R ⊗[K] E))
  left_inv S := by rw [congrPt_congrPt, Units.mul_inv, congrPt_one]
  right_inv S := by rw [congrPt_congrPt, Units.inv_mul, congrPt_one]
  map_add' := congrPt_add _
  continuous_toFun := continuous_congrPt _
  continuous_invFun := continuous_congrPt _
@[simp]
theorem congrHom_mat (g : GL (Fin n) (R ⊗[K] E)) (S : HermSp K E R n) :
    (congrHom K E R n g S).mat = cTr K E R (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) * S.mat *
      (g : Matrix (Fin n) (Fin n) (R ⊗[K] E)) := rfl
variable (K E R n) in

def ctGL (g : GL (Fin n) (R ⊗[K] E)) : GL (Fin n) (R ⊗[K] E) where
  val := cTr K E R (g : Matrix (Fin n) (Fin n) (R ⊗[K] E))
  inv := cTr K E R ((g⁻¹ : GL (Fin n) (R ⊗[K] E)) : Matrix (Fin n) (Fin n) (R ⊗[K] E))
  val_inv := by rw [← cTr_mul, Units.inv_mul, cTr_one]
  inv_val := by rw [← cTr_mul, Units.mul_inv, cTr_one]
def congrAll (g : GL (Fin n) (R ⊗[K] E)) :
    FrameSp K E R (Fin n) n ≃ₜ+ FrameSp K E R (Fin n) n :=
  (frameSMulHom K E R (Fin n) n (ctGL K E R n g)).trans (frameMulHom K E R (Fin n) n g)
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
end Congr
section Split
variable {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
  [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {n : ℕ}
theorem exists_conj_eq_neg_swm : ∃ δ : E, δ ≠ 0 ∧ conj K E δ = -δ := by
  have hx : ∃ x : E, x ∉ Set.range (algebraMap K E) := by
    by_contra h
    push Not at h
    have hbij : Function.Bijective (Algebra.linearMap K E) :=
      ⟨(algebraMap K E).injective, fun y ↦ h y⟩
    have h1 := (LinearEquiv.ofBijective (Algebra.linearMap K E) hbij).finrank_eq
    rw [Module.finrank_self, Algebra.IsQuadraticExtension.finrank_eq_two] at h1
    norm_num at h1
  obtain ⟨x, hx⟩ := hx
  refine ⟨x - conj K E x, ?_, ?_⟩
  · intro h0
    apply hx
    refine ⟨(2 : K)⁻¹ * Algebra.trace K E x, ?_⟩
    have h1 := add_conj (F := K) x
    have h2 : conj K E x = x := (sub_eq_zero.1 h0).symm
    rw [h2] at h1
    rw [map_mul, ← h1, ← two_mul, ← mul_assoc, ← map_ofNat (algebraMap K E) 2, ← map_mul,
      inv_mul_cancel₀ (two_ne_zero' K), map_one, one_mul]
  · rw [map_sub, conj_conj]
    ring
variable (K E R) in

def epsU : (R ⊗[K] E)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : E →ₐ[K] R ⊗[K] E).toMonoidHom
    (Units.mk0 (exists_conj_eq_neg_swm (K := K) (E := E)).choose
      (exists_conj_eq_neg_swm (K := K) (E := E)).choose_spec.1)
theorem conjBase_epsU : conjBase K E R (epsU K E R : R ⊗[K] E) = -(epsU K E R : R ⊗[K] E) := by
  show conjBase K E R ((1 : R) ⊗ₜ[K] (exists_conj_eq_neg_swm (K := K) (E := E)).choose) =
    -((1 : R) ⊗ₜ[K] (exists_conj_eq_neg_swm (K := K) (E := E)).choose)
  rw [conjBase_tmul, (exists_conj_eq_neg_swm (K := K) (E := E)).choose_spec.2, TensorProduct.tmul_neg]
theorem conjBase_epsU_inv :
    conjBase K E R ((epsU K E R)⁻¹ : (R ⊗[K] E)ˣ) = -((epsU K E R)⁻¹ : (R ⊗[K] E)ˣ) := by
  have h1 := congrArg (conjBase K E R) (Units.inv_mul (epsU K E R))
  rw [map_mul, conjBase_epsU, map_one] at h1
  have h2 := Units.mul_inv (epsU K E R)
  linear_combination (-(conjBase K E R ((epsU K E R)⁻¹ : (R ⊗[K] E)ˣ))) * h2 -
    ((epsU K E R)⁻¹ : (R ⊗[K] E)ˣ) * h1
abbrev halfA (K E R : Type*) [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R] :
    R ⊗[K] E := algebraMap K (R ⊗[K] E) (2 : K)⁻¹
theorem two_mul_halfA : (2 : R ⊗[K] E) * halfA K E R = 1 := by
  rw [halfA, ← map_ofNat (algebraMap K (R ⊗[K] E)) 2, ← map_mul,
    mul_inv_cancel₀ (two_ne_zero' K), map_one]
theorem conjBase_halfA : conjBase K E R (halfA K E R) = halfA K E R := by
  rw [halfA, Algebra.algebraMap_eq_smul_one, Chart.conjBase_smul, map_one]
theorem cTr_apply {l m : Type*} (M : Matrix l m (R ⊗[K] E)) (i : m) (j : l) :
    cTr K E R M i j = conjBase K E R (M j i) := rfl
theorem HermSp.mat_apply_swap (S : HermSp K E R n) (i j : Fin n) :
    conjBase K E R (S.mat j i) = S.mat i j := by
  have := congrFun (congrFun (HermSp.cTr_mat S) i) j
  rwa [cTr_apply] at this
def hPartM (X : Matrix (Fin n) (Fin n) (R ⊗[K] E)) : Matrix (Fin n) (Fin n) (R ⊗[K] E) :=
  halfA K E R • (X + cTr K E R X)
def sPartM (X : Matrix (Fin n) (Fin n) (R ⊗[K] E)) : Matrix (Fin n) (Fin n) (R ⊗[K] E) :=
  (halfA K E R * ((epsU K E R)⁻¹ : (R ⊗[K] E)ˣ)) • (X - cTr K E R X)
theorem hPartM_mem (X : Matrix (Fin n) (Fin n) (R ⊗[K] E)) : hPartM X ∈ hermSub K E R n := by
  show cTr K E R (hPartM X) = hPartM X
  ext i j
  simp only [hPartM, cTr_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add,
    conjBase_halfA, Chart.conjBase_conjBase]
  ring
theorem sPartM_mem (X : Matrix (Fin n) (Fin n) (R ⊗[K] E)) : sPartM X ∈ hermSub K E R n := by
  show cTr K E R (sPartM X) = sPartM X
  ext i j
  simp only [sPartM, cTr_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub,
    conjBase_halfA, conjBase_epsU_inv, Chart.conjBase_conjBase]
  ring
variable (K E R n) in

def splitHom : (HermSp K E R n × HermSp K E R n) ≃ₜ+ FrameSp K E R (Fin n) n where
  toFun p := (p.1.mat + (epsU K E R : R ⊗[K] E) • p.2.mat : Matrix (Fin n) (Fin n) (R ⊗[K] E))
  invFun X := (⟨hPartM (X : Matrix (Fin n) (Fin n) (R ⊗[K] E)), hPartM_mem _⟩,
    ⟨sPartM (X : Matrix (Fin n) (Fin n) (R ⊗[K] E)), sPartM_mem _⟩)
  left_inv p := by
    refine Prod.ext (HermSp.ext' ?_) (HermSp.ext' ?_)
    · ext i j
      show hPartM (p.1.mat + (epsU K E R : R ⊗[K] E) • p.2.mat) i j = p.1.mat i j
      simp only [hPartM, cTr_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_add,
        map_mul, conjBase_epsU, HermSp.mat_apply_swap]
      linear_combination (p.1.mat i j) * (two_mul_halfA (K := K) (E := E) (R := R))
    · ext i j
      show sPartM (p.1.mat + (epsU K E R : R ⊗[K] E) • p.2.mat) i j = p.2.mat i j
      simp only [sPartM, cTr_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        smul_eq_mul, map_add, map_mul, conjBase_epsU, HermSp.mat_apply_swap]
      linear_combination (p.2.mat i j) * (two_mul_halfA (K := K) (E := E) (R := R)) +
        (2 * halfA K E R * p.2.mat i j) * Units.inv_mul (epsU K E R)
  right_inv X := by
    refine Matrix.ext fun i j ↦ ?_
    show (hPartM (Chart.toM X) + (epsU K E R : R ⊗[K] E) • sPartM (Chart.toM X)) i j =
      Chart.toM X i j
    simp only [hPartM, sPartM, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (Chart.toM X i j) * (two_mul_halfA (K := K) (E := E) (R := R)) +
      (halfA K E R * (Chart.toM X i j - cTr K E R (Chart.toM X) i j)) *
        Units.mul_inv (epsU K E R)
  map_add' p q := by
    show ((p.1 + q.1).mat + (epsU K E R : R ⊗[K] E) • (p.2 + q.2).mat : Matrix (Fin n) (Fin n) _) =
      (p.1.mat + (epsU K E R : R ⊗[K] E) • p.2.mat) + (q.1.mat + (epsU K E R : R ⊗[K] E) • q.2.mat)
    rw [show (p.1 + q.1).mat = p.1.mat + q.1.mat from rfl,
      show (p.2 + q.2).mat = p.2.mat + q.2.mat from rfl, smul_add]
    abel
  continuous_toFun := by
    have hc : Continuous (fun S : HermSp K E R n ↦ S.mat) := continuous_induced_dom
    exact (hc.comp continuous_fst).add ((continuous_const_smul (epsU K E R : R ⊗[K] E)).comp
      (hc.comp continuous_snd))
  continuous_invFun := by
    have hct : Continuous (fun X : FrameSp K E R (Fin n) n ↦ cTr K E R (Chart.toM X)) :=
      (continuous_id.matrix_map (continuous_conjBase R)).matrix_transpose
    refine Continuous.prodMk ?_ ?_
    · refine continuous_induced_rng.2 ?_
      show Continuous fun X : FrameSp K E R (Fin n) n ↦
        halfA K E R • (Chart.toM X + cTr K E R (Chart.toM X))
      exact (continuous_const_smul _).comp
        ((show Continuous (fun X : FrameSp K E R (Fin n) n ↦ Chart.toM X) from continuous_id).add hct)
    · refine continuous_induced_rng.2 ?_
      show Continuous fun X : FrameSp K E R (Fin n) n ↦
        (halfA K E R * ((epsU K E R)⁻¹ : (R ⊗[K] E)ˣ)) •
          (Chart.toM X - cTr K E R (Chart.toM X))
      exact (continuous_const_smul _).comp
        ((show Continuous (fun X : FrameSp K E R (Fin n) n ↦ Chart.toM X) from continuous_id).sub hct)
variable (K E R n) in

def congrPair (g : GL (Fin n) (R ⊗[K] E)) :
    (HermSp K E R n × HermSp K E R n) ≃ₜ+ (HermSp K E R n × HermSp K E R n) where
  toFun p := (congrHom K E R n g p.1, congrHom K E R n g p.2)
  invFun p := ((congrHom K E R n g).symm p.1, (congrHom K E R n g).symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [map_add]
  continuous_toFun := (congrHom K E R n g).continuous.prodMap (congrHom K E R n g).continuous
  continuous_invFun :=
    (congrHom K E R n g).symm.continuous.prodMap (congrHom K E R n g).symm.continuous
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
end Split
section Joint
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [Field R] [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable [LocallyCompactSpace R] [T2Space R] [SecondCountableTopology R]
end Joint
section Places
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
end Places
end SwmCone
end GroundTheory.Heights₂.Theta


