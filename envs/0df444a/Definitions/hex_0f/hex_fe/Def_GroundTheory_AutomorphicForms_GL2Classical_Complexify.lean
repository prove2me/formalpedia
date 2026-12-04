-- Prove2me | Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
-- name    : GroundTheory_AutomorphicForms_GL2Classical_Complexify
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:32:03.192124+00:00
-- url     : https://prove2.me/theorems/0ffe8b07-bd94-53dc-ba9b-eac4b4794a8c
-- title:
--   Complexify
-- statement:
--   Definitions and structural lemmas for Complexify, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_20.hex_42.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_apply
import Theorems.hex_7c.hex_cf.Thm_GroundTheory_Automorphic_GL2Classical_liftEquiv_symm_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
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
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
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
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL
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
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open NumberField Matrix
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
def archRealEquiv : ArchMatrix ℚ 2 ≃+* Matrix (Fin 2) (Fin 2) ℝ :=
  (archMatrixEquiv ℚ 2).symm.trans (RingEquiv.mapMatrix GroundTheory.Global.RationalIdeles.realEquiv)
theorem archRealEquiv_apply (M : ArchMatrix ℚ 2) (i j : Fin 2) :
    archRealEquiv M i j = archLin M i j := rfl
theorem archRealEquiv_smul (r : ℝ) (M : ArchMatrix ℚ 2) :
    archRealEquiv (r • M) = r • archRealEquiv M := by
  ext i j
  rw [archRealEquiv_apply, map_smul, Matrix.smul_apply, archRealEquiv_apply]
  rfl
def lieRealMat (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) : Matrix (Fin 2) (Fin 2) ℝ :=
  archRealEquiv (X : ArchMatrix ℚ 2)
def lieOfRealMat (A : Matrix (Fin 2) (Fin 2) ℝ) : (isExpLieAlgebra ℚ 2).lieSubalgebra :=
  ⟨archRealEquiv.symm A, (isExpLieAlgebra ℚ 2).mem_lieSubalgebra.2 Submodule.mem_top⟩
@[simp] theorem lieRealMat_lieOfRealMat (A : Matrix (Fin 2) (Fin 2) ℝ) :
    lieRealMat (lieOfRealMat A) = A :=
  archRealEquiv.apply_symm_apply A
@[simp] theorem lieOfRealMat_lieRealMat (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    lieOfRealMat (lieRealMat X) = X :=
  Subtype.ext (archRealEquiv.symm_apply_apply _)
theorem lieRealMat_add (X Y : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    lieRealMat (X + Y) = lieRealMat X + lieRealMat Y :=
  map_add archRealEquiv _ _
theorem lieRealMat_smul (r : ℝ) (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    lieRealMat (r • X) = r • lieRealMat X :=
  archRealEquiv_smul r _
theorem lieRealMat_lie (X Y : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    lieRealMat ⁅X, Y⁆ = lieRealMat X * lieRealMat Y - lieRealMat Y * lieRealMat X := by
  simp only [lieRealMat, LieSubalgebra.coe_bracket, Ring.lie_def, map_sub, map_mul]
theorem lieOfRealMat_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    lieOfRealMat (A + B) = lieOfRealMat A + lieOfRealMat B := by
  rw [← lieOfRealMat_lieRealMat (lieOfRealMat A + lieOfRealMat B), lieRealMat_add]
  simp
theorem lieOfRealMat_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    lieOfRealMat (r • A) = r • lieOfRealMat A := by
  rw [← lieOfRealMat_lieRealMat (r • lieOfRealMat A), lieRealMat_smul]
  simp
theorem lieOfRealMat_lie (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    lieOfRealMat (A * B - B * A) = ⁅lieOfRealMat A, lieOfRealMat B⁆ := by
  rw [← lieOfRealMat_lieRealMat ⁅lieOfRealMat A, lieOfRealMat B⁆, lieRealMat_lie]
  simp
def realOpGL2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Module.End ℂ (archSmooth ℚ 2) :=
  uAction (UniversalEnvelopingAlgebra.ι ℝ (lieOfRealMat A))
theorem realOpGL2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    realOpGL2 (A + B) = realOpGL2 A + realOpGL2 B := by
  simp only [realOpGL2, lieOfRealMat_add, map_add]
theorem realOpGL2_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    realOpGL2 (r • A) = (r : ℂ) • realOpGL2 A := by
  simp only [realOpGL2, lieOfRealMat_smul, map_smul]
  ext φ g
  simp
theorem realOpGL2_lie (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    realOpGL2 (A * B - B * A) = realOpGL2 A * realOpGL2 B - realOpGL2 B * realOpGL2 A := by
  simp only [realOpGL2, lieOfRealMat_lie, LieHom.map_lie, Ring.lie_def, map_sub, map_mul]
def reMat (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ := B.map Complex.re
def imMat (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ := B.map Complex.im
@[simp] theorem reMat_apply (B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : reMat B i j = (B i j).re := rfl
@[simp] theorem imMat_apply (B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : imMat B i j = (B i j).im := rfl
theorem reMat_add (B C : Matrix (Fin 2) (Fin 2) ℂ) : reMat (B + C) = reMat B + reMat C := by
  ext i j; simp
theorem imMat_add (B C : Matrix (Fin 2) (Fin 2) ℂ) : imMat (B + C) = imMat B + imMat C := by
  ext i j; simp
theorem reMat_smul (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    reMat (c • B) = c.re • reMat B + (-c.im) • imMat B := by
  ext i j; simp; ring
theorem imMat_smul (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    imMat (c • B) = c.re • imMat B + c.im • reMat B := by
  ext i j; simp
theorem reMat_mul (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    reMat (B * C) = reMat B * reMat C + (-1 : ℝ) • (imMat B * imMat C) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
theorem imMat_mul (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    imMat (B * C) = reMat B * imMat C + imMat B * reMat C := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
def complexOpGL2 (B : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (archSmooth ℚ 2) :=
  realOpGL2 (reMat B) + Complex.I • realOpGL2 (imMat B)
theorem complexOpGL2_add (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    complexOpGL2 (B + C) = complexOpGL2 B + complexOpGL2 C := by
  simp only [complexOpGL2, reMat_add, imMat_add, realOpGL2_add, smul_add]
  abel
theorem complexOpGL2_smul (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    complexOpGL2 (c • B) = c • complexOpGL2 B := by
  simp only [complexOpGL2, reMat_smul, imMat_smul, realOpGL2_add, realOpGL2_smul, smul_add, smul_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [add_smul, Complex.ofReal_neg]
  match_scalars
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring
theorem complexOpGL2_lie (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    complexOpGL2 (B * C - C * B) = complexOpGL2 B * complexOpGL2 C - complexOpGL2 C * complexOpGL2 B := by
  have hre : reMat (B * C - C * B) = (reMat B * reMat C - reMat C * reMat B) +
      (-1 : ℝ) • (imMat B * imMat C - imMat C * imMat B) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ (C * B), reMat_add, reMat_smul,
      reMat_mul, reMat_mul]
    ext i j; simp; ring
  have him : imMat (B * C - C * B) = (reMat B * imMat C - imMat C * reMat B) +
      (imMat B * reMat C - reMat C * imMat B) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (C * B), imMat_add, imMat_smul, imMat_mul, imMat_mul]
    ext i j; simp; ring
  simp only [complexOpGL2, hre, him, realOpGL2_add, realOpGL2_smul, realOpGL2_lie]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, Complex.I_mul_I]
  push_cast
  match_scalars <;> ring_nf
def complexOpGL2Lie : HarishChandra.gl 2 →ₗ⁅ℂ⁆ Module.End ℂ (archSmooth ℚ 2) where
  toFun := complexOpGL2
  map_add' := complexOpGL2_add
  map_smul' := complexOpGL2_smul
  map_lie' {B C} := by
    simp only [Ring.lie_def]
    exact complexOpGL2_lie B C
def gl2ArchRep : HarishChandra.U 2 →ₐ[ℂ] Module.End ℂ (archSmooth ℚ 2) :=
  UniversalEnvelopingAlgebra.lift ℂ complexOpGL2Lie
@[simp] theorem gl2ArchRep_ι (B : HarishChandra.gl 2) :
    gl2ArchRep (UniversalEnvelopingAlgebra.ι ℂ B) = complexOpGL2 B :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ complexOpGL2Lie B
def gl2ComplexifyLie : (isExpLieAlgebra ℚ 2).lieSubalgebra →ₗ⁅ℝ⁆ HarishChandra.U 2 where
  toFun X := UniversalEnvelopingAlgebra.ι ℂ ((lieRealMat X).map (↑))
  map_add' X Y := by
    rw [lieRealMat_add, Matrix.map_add _ Complex.ofReal_add, map_add]
  map_smul' r X := by
    rw [lieRealMat_smul, RingHom.id_apply]
    have : (r • lieRealMat X).map ((↑) : ℝ → ℂ) = (r : ℂ) • (lieRealMat X).map (↑) := by
      ext i j; simp
    rw [this, map_smul, Complex.coe_smul]
  map_lie' {X Y} := by
    have e : (lieRealMat ⁅X, Y⁆).map ((↑) : ℝ → ℂ) =
        ⁅(lieRealMat X).map ((↑) : ℝ → ℂ), (lieRealMat Y).map ((↑) : ℝ → ℂ)⁆ := by
      rw [lieRealMat_lie, Ring.lie_def]
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    show UniversalEnvelopingAlgebra.ι ℂ ((lieRealMat ⁅X, Y⁆).map ((↑) : ℝ → ℂ)) = _
    rw [e, LieHom.map_lie]
def gl2Complexify : UEnv ℚ 2 →ₐ[ℝ] HarishChandra.U 2 :=
  UniversalEnvelopingAlgebra.lift ℝ gl2ComplexifyLie
end GL2Classical
end
end GroundTheory.Automorphic


