-- Prove2me | Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:15.060151+00:00
-- url     : https://prove2.me/theorems/a7c8bc5f-ef2c-5cad-8d7a-493b66cdba91
-- title:
--   GKStable
-- statement:
--   Definitions and structural lemmas for GKStable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean

import Mathlib
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_7e.hex_ee.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_isSmoothKZ
import Theorems.hex_a4.hex_cc.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_exists_aeval_laplacian_sliceL_eq_zero
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_e2.hex_37.Thm_GroundTheory_Automorphic_AutomorphicForm_automorphicForms_le_smoothKZ
import Theorems.hex_6c.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_parGL
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_4a.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_infEmb
import Theorems.hex_48.hex_2b.Thm_GroundTheory_Automorphic_AutomorphicForm_cuspForms_le_automorphicForms
import Theorems.hex_d3.hex_ad.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archCartanData
import Theorems.hex_55.hex_99.Thm_GroundTheory_Automorphic_AutomorphicForm_height_mul_le
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_29.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_isAutomorphicForm_iff
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_03.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_le
import Theorems.hex_fb.hex_11.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_one
import Theorems.hex_a5.hex_75.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_pos
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_fa.hex_34.Thm_GroundTheory_Automorphic_AutomorphicForm_measurableSet_unipFundamentalDomain
import Theorems.hex_39.hex_74.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_heightConst
import Theorems.hex_51.hex_7f.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_infEmb
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_0a.hex_82.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_convDeriv
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_0e.hex_4f.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_kernel_eq_conv_of_aeval_laplacian
import Theorems.hex_00.hex_41.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasCompactSupport_convDeriv
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_bc.hex_65.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_locallyCompactSpace
import Theorems.hex_6f.hex_bd.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_rightDeriv_eq_integral_convDeriv
import Theorems.hex_06.hex_82.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_secondCountableTopology
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_c5.hex_97.Thm_GroundTheory_Automorphic_Reduction_continuous_GL_apply
import Theorems.hex_9b.hex_13.Thm_GroundTheory_Automorphic_Reduction_continuous_infAt
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_7e.hex_06.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___apply_ad6675253a6e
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
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.coe_parGL
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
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
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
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
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
namespace IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
def GKModule.comap {K : Subgroup G} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (M : h.GKModule K V) (j : W →ₗ[ℂ] V) (hj : Function.Injective j)
    (ρ : h.lieSubalgebra →ₗ⁅ℝ⁆ Module.End ℂ W) (σ : Representation ℂ K W)
    (hρ : ∀ X w, j (ρ X w) = M.ρ X (j w)) (hσ : ∀ k w, j (σ k w) = M.σ k (j w)) :
    h.GKModule K W where
  ρ := ρ
  σ := σ
  locallyFinite w := by
    have := M.locallyFinite (j w)
    have hle : (Submodule.span ℂ (range fun k : K => σ k w)).map j ≤
        Submodule.span ℂ (range fun k : K => M.σ k (j w)) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨k, rfl⟩
      rw [hσ]
      exact Submodule.subset_span ⟨k, rfl⟩
    have : FiniteDimensional ℂ ((Submodule.span ℂ (range fun k : K => σ k w)).map j) :=
      Submodule.finiteDimensional_of_le hle
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective j hj _).symm
  hasContinuousCoeff φ w := by
    obtain ⟨j', hj'⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.2 hj)
    have e : (fun k : K => φ (σ k w)) = fun k => (φ ∘ₗ j') (M.σ k (j w)) := by
      funext k
      rw [← hσ, LinearMap.comp_apply, ← LinearMap.comp_apply j' j, hj', LinearMap.id_apply]
    rw [e]
    exact M.hasContinuousCoeff _ _
  hasDerivAt_coeff X hX φ w := by
    obtain ⟨j', hj'⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.2 hj)
    have key : ∀ v, φ v = (φ ∘ₗ j') (j v) := fun v => by
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply j' j, hj', LinearMap.id_apply]
    have := M.hasDerivAt_coeff X hX (φ ∘ₗ j') (j w)
    simp only [key, hσ, hρ]
    exact this
  map_ρ k X w := hj (by rw [hσ, hρ, hρ, hσ, M.map_ρ])
end IsExpLieAlgebra
namespace AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
instance : LocallyCompactSpace (ArchMatrix K n)ˣ :=
  Units.isOpenEmbedding_val.locallyCompactSpace
instance : LocallyCompactSpace (archGroup K n) :=
  (isOpen_univ : IsOpen (univ : Set (ArchMatrix K n)ˣ)).locallyCompactSpace
instance : SecondCountableTopology (ArchMatrix K n)ˣ :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
instance : SecondCountableTopology (archGroup K n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
theorem finAt_infEmb (v : HeightOneSpectrum (𝓞 K)) (y : archGroup K n) :
    finAt v (infEmb K n y) = 1 := by
  show (AdelicGLn.finiteRestrictedEquiv K n (AdelicGLn.prodEquiv K n (infEmb K n y)).2) v = 1
  rw [prodEquiv_infEmb, map_one]
  rfl
theorem continuous_infAt_infEmb (w : InfinitePlace K) :
    Continuous fun y : archGroup K n => infAt w (infEmb K n y) :=
  (continuous_infAt w).comp continuous_infEmb
theorem exists_height_infEmb_le {S : Set (archGroup K n)} (hS : IsCompact S) :
    ∃ M : ℝ, ∀ y ∈ S, height (infEmb K n y) ≤ M := by
  classical
  set F : archGroup K n → ℝ := fun y => 1 + ∑ w : InfinitePlace K, ∑ i : Fin n, ∑ j : Fin n,
    (‖(infAt w (infEmb K n y) : Matrix (Fin n) (Fin n) w.Completion) i j‖ +
      ‖(((infAt w (infEmb K n y))⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion) i j‖)
  have hF : Continuous F := continuous_const.add (continuous_finsetSum _ fun w _ =>
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((continuous_GL_apply i j).comp (continuous_infAt_infEmb w)).norm).add
        (((continuous_GL_apply i j).comp (continuous_infAt_infEmb w).inv).norm))
  obtain ⟨c, hc⟩ := hS.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨∏ w : InfinitePlace K, (max 1 c) ^ w.mult, fun y hy => ?_⟩
  have hFy : F y ≤ max 1 c := (le_trans (le_abs_self _) (by simpa using hc y hy)).trans
    (le_max_right _ _)
  have hterm : ∀ w i j, ‖(infAt w (infEmb K n y) : Matrix (Fin n) (Fin n) w.Completion) i j‖ +
      ‖(((infAt w (infEmb K n y))⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion) i j‖
        ≤ F y := by
    intro w i j
    have h1 := Finset.single_le_sum (f := fun j =>
      ‖(infAt w (infEmb K n y) : Matrix (Fin n) (Fin n) w.Completion) i j‖ +
      ‖(((infAt w (infEmb K n y))⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion) i j‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j : Fin n,
      (‖(infAt w (infEmb K n y) : Matrix (Fin n) (Fin n) w.Completion) i j‖ +
      ‖(((infAt w (infEmb K n y))⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion) i j‖))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    have h3 := Finset.single_le_sum (f := fun w : InfinitePlace K => ∑ i : Fin n, ∑ j : Fin n,
      (‖(infAt w (infEmb K n y) : Matrix (Fin n) (Fin n) w.Completion) i j‖ +
      ‖(((infAt w (infEmb K n y))⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion) i j‖))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.mem_univ w)
    simp only [F]
    linarith
  have hloc : ∀ w, locHeight (infAt w (infEmb K n y)) ≤ max 1 c := fun w =>
    locHeight_le (le_max_left _ _)
      (fun i j => le_trans (le_add_of_nonneg_right (norm_nonneg _)) ((hterm w i j).trans hFy))
      (fun i j => le_trans (le_add_of_nonneg_left (norm_nonneg _)) ((hterm w i j).trans hFy))
  unfold height
  rw [finprod_eq_one_of_forall_eq_one (fun v => by rw [finAt_infEmb, locHeight_one]), mul_one]
  exact Finset.prod_le_prod (fun w _ => pow_nonneg (locHeight_pos _).le _)
    fun w _ => pow_le_pow_left₀ (locHeight_pos _).le (hloc w) _
section Integral
variable [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)]
theorem HasModerateGrowth.of_eq_integral {φ ψ : AdelicGLn.AdelicGL K n → ℂ}
    (hφ : HasModerateGrowth φ) (μ : Measure (archGroup K n)) [μ.IsHaarMeasure]
    {D : archGroup K n → ℂ} (hD : Continuous D) (hDc : HasCompactSupport D)
    (hψ : ∀ g, ψ g = ∫ y, φ (g * infEmb K n y) * D y ∂μ) : HasModerateGrowth ψ := by
  obtain ⟨C, N, hC⟩ := hφ
  obtain ⟨M, hM⟩ := exists_height_infEmb_le (K := K) (n := n) hDc.isCompact
  set M' := max M 1
  have hc0 : 0 ≤ heightConst K n := le_trans zero_le_one one_le_heightConst
  refine ⟨|C| * (heightConst K n * M') ^ N * ∫ y, ‖D y‖ ∂μ, N, fun g => ?_⟩
  rw [hψ]
  have hb : ∀ y, ‖φ (g * infEmb K n y) * D y‖ ≤
      |C| * (heightConst K n * M') ^ N * height g ^ N * ‖D y‖ := by
    intro y
    by_cases hy : y ∈ tsupport D
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hhg := height_pos g
      calc ‖φ (g * infEmb K n y)‖ ≤ C * height (g * infEmb K n y) ^ N := hC _
        _ ≤ |C| * height (g * infEmb K n y) ^ N :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (height_pos _).le _)
        _ ≤ |C| * (heightConst K n * height g * M') ^ N := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (height_pos _).le ?_ _) (abs_nonneg _)
            calc height (g * infEmb K n y)
                ≤ heightConst K n * height g * height (infEmb K n y) := height_mul_le _ _
              _ ≤ heightConst K n * height g * M' :=
                  mul_le_mul_of_nonneg_left ((hM y hy).trans (le_max_left _ _))
                    (mul_nonneg hc0 hhg.le)
        _ = |C| * (heightConst K n * M') ^ N * height g ^ N := by ring
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, norm_zero, mul_zero]
  have hint : Integrable (fun y => ‖D y‖) μ := hD.norm.integrable_of_hasCompactSupport hDc.norm
  calc ‖∫ y, φ (g * infEmb K n y) * D y ∂μ‖
      ≤ ∫ y, |C| * (heightConst K n * M') ^ N * height g ^ N * ‖D y‖ ∂μ :=
        norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall hb)
    _ = |C| * (heightConst K n * M') ^ N * (∫ y, ‖D y‖ ∂μ) * height g ^ N := by
        rw [integral_const_mul]; ring
theorem IsCuspidal.of_eq_integral {φ ψ : AdelicGLn.AdelicGL K n → ℂ} (hφc : Continuous φ)
    (hφ : IsCuspidal φ) (μ : Measure (archGroup K n)) [μ.IsHaarMeasure]
    {D : archGroup K n → ℂ} (hD : Continuous D) (hDc : HasCompactSupport D)
    (hψ : ∀ g, ψ g = ∫ y, φ (g * infEmb K n y) * D y ∂μ) : IsCuspidal ψ := by
  intro r hr hrn g
  obtain ⟨C, hC, hDC⟩ := exists_isCompact_superset_unipFundamentalDomain (K := K) (n := n) (r := r)
  set F : (UPos n r → 𝔸[K]) × archGroup K n → ℂ :=
    fun p => φ (unipGL p.1 * g * infEmb K n p.2) * D p.2 with hF
  have hFc : Continuous F :=
    (hφc.comp ((continuous_unipGL.comp continuous_fst).mul continuous_const |>.mul
      (continuous_infEmb.comp continuous_snd))).mul (hD.comp continuous_snd)
  have hint : Integrable F ((unipMeasure K n r).restrict (unipFundamentalDomain K n r) |>.prod μ) := by
    have e : ((unipMeasure K n r).restrict (unipFundamentalDomain K n r)).prod μ =
        ((unipMeasure K n r).prod μ).restrict (unipFundamentalDomain K n r ×ˢ univ) := by
      rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.restrict_univ]
    rw [e]
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (hFc.continuousOn.integrableOn_compact (hC.prod hDc.isCompact))
      (measurableSet_unipFundamentalDomain.prod MeasurableSet.univ) fun p hp => ?_
    have hy : p.2 ∉ tsupport D := fun hy => hp.2 ⟨hDC hp.1.1, hy⟩
    simp [hF, image_eq_zero_of_notMem_tsupport hy]
  show ∫ X in unipFundamentalDomain K n r, ψ (unipGL X * g) ∂unipMeasure K n r = 0
  simp_rw [hψ]
  have := integral_integral_swap (f := fun X y => F (X, y)) hint
  simp only [hF] at this
  rw [this]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  show ∫ x in unipFundamentalDomain K n r, φ (unipGL x * g * infEmb K n y) * D y ∂unipMeasure K n r = 0
  rw [integral_mul_const]
  have h0 := hφ r hr hrn (g * infEmb K n y)
  simp only [constantTerm, ← mul_assoc] at h0
  simp [h0]
end Integral
theorem exists_integral_uAction_ι [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)]
    {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsSmoothKZ φ) (μ : Measure (archGroup K n))
    [μ.IsHaarMeasure] (X : (isExpLieAlgebra K n).lieSubalgebra) :
    ∃ D : archGroup K n → ℂ, Continuous D ∧ HasCompactSupport D ∧ ∀ g,
      (AutomorphicForm.uAction (UniversalEnvelopingAlgebra.ι ℝ X) ⟨φ, hφ.isSmooth.1⟩ :
        AdelicGLn.AdelicGL K n → ℂ) g = ∫ y, φ (g * infEmb K n y) * D y ∂μ := by
  obtain ⟨d, b, ε, B, hε, horth, hsymm, hinv, hK⟩ := exists_archCartanData K n
  obtain ⟨P, hPm, hPd, hP⟩ := hφ.exists_aeval_laplacian_sliceL_eq_zero b ε B hε horth hsymm hinv hK
  obtain ⟨κ, hκs, hκc, -, hκ⟩ := (isExpLieAlgebra K n).exists_kernel_eq_conv_of_aeval_laplacian μ b P
    hPm hPd Filter.univ_mem
  refine ⟨(isExpLieAlgebra K n).convDeriv ((isExpLieAlgebra K n).ofLie X) κ,
    IsExpLieAlgebra.continuous_convDeriv hκs _, IsExpLieAlgebra.hasCompactSupport_convDeriv hκc _,
    fun g => ?_⟩
  rw [uAction_ι_apply]
  have hconv : ∀ x, archSlice φ g x = ∫ y, archSlice φ g (x * y) * κ y ∂μ :=
    fun x => hκ (sliceL g ⟨φ, hφ.isSmooth.1⟩) (hP g) x
  rw [IsExpLieAlgebra.rightDeriv_eq_integral_convDeriv hκs hκc (hφ.isSmooth.1 g) hconv]
  simp only [archSlice_apply, one_mul]
theorem IsAutomorphicForm.uAction_ι {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsAutomorphicForm φ)
    (X : (isExpLieAlgebra K n).lieSubalgebra) :
    IsAutomorphicForm (AutomorphicForm.uAction (UniversalEnvelopingAlgebra.ι ℝ X)
      ⟨φ, hφ.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ) := by
  let _ : MeasurableSpace (archGroup K n) := borel _
  have _ : BorelSpace (archGroup K n) := ⟨rfl⟩
  obtain ⟨D, hD, hDc, hrep⟩ := exists_integral_uAction_ι hφ.isSmoothKZ Measure.haar X
  rw [isAutomorphicForm_iff]
  exact ⟨hφ.isSmoothKZ.uAction _, hφ.hasModerateGrowth.of_eq_integral Measure.haar hD hDc hrep⟩
theorem mem_cuspForms_uAction_ι {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : φ ∈ cuspForms K n)
    (X : (isExpLieAlgebra K n).lieSubalgebra) :
    (AutomorphicForm.uAction (UniversalEnvelopingAlgebra.ι ℝ X) ⟨φ, hφ.1.isSmooth.1⟩ :
      AdelicGLn.AdelicGL K n → ℂ) ∈ cuspForms K n := by
  let _ : MeasurableSpace (archGroup K n) := borel _
  have _ : BorelSpace (archGroup K n) := ⟨rfl⟩
  obtain ⟨D, hD, hDc, hrep⟩ := exists_integral_uAction_ι hφ.1.isSmoothKZ Measure.haar X
  exact ⟨hφ.1.uAction_ι X, IsCuspidal.of_eq_integral hφ.1.continuous hφ.2 Measure.haar hD hDc hrep⟩
theorem coe_uAction_algebraMap (r : ℝ) (φ : archSmooth K n) :
    ((AutomorphicForm.uAction (algebraMap ℝ (UEnv K n) r) φ : archSmooth K n) :
      AdelicGLn.AdelicGL K n → ℂ) = (r : ℂ) • (φ : AdelicGLn.AdelicGL K n → ℂ) := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]
  funext g
  simp [Complex.real_smul]
theorem coe_uAction_mul (a b : UEnv K n) (φ : archSmooth K n) :
    ((AutomorphicForm.uAction (a * b) φ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) =
      ((AutomorphicForm.uAction a (AutomorphicForm.uAction b φ) : archSmooth K n) :
        AdelicGLn.AdelicGL K n → ℂ) := by
  rw [map_mul, Module.End.mul_apply]
theorem IsAutomorphicForm.uAction (u : UEnv K n) :
    ∀ {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsAutomorphicForm φ),
      IsAutomorphicForm (AutomorphicForm.uAction u ⟨φ, hφ.isSmooth.1⟩ :
        AdelicGLn.AdelicGL K n → ℂ) := by
  induction u using UEnv.induction with
  | halg r =>
    intro φ hφ
    rw [coe_uAction_algebraMap]
    exact hφ.smul _
  | hι X => exact fun hφ => hφ.uAction_ι X
  | hmul a b ha hb =>
    intro φ hφ
    rw [coe_uAction_mul]
    exact ha (hb hφ)
  | hadd a b ha hb =>
    intro φ hφ
    rw [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact (ha hφ).add (hb hφ)
theorem mem_cuspForms_uAction (u : UEnv K n) :
    ∀ {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : φ ∈ cuspForms K n),
      (AutomorphicForm.uAction u ⟨φ, hφ.1.isSmooth.1⟩ : AdelicGLn.AdelicGL K n → ℂ) ∈
        cuspForms K n := by
  induction u using UEnv.induction with
  | halg r =>
    intro φ hφ
    rw [coe_uAction_algebraMap]
    exact (cuspForms K n).smul_mem _ hφ
  | hι X => exact fun hφ => mem_cuspForms_uAction_ι hφ X
  | hmul a b ha hb =>
    intro φ hφ
    rw [coe_uAction_mul]
    exact ha (hb hφ)
  | hadd a b ha hb =>
    intro φ hφ
    rw [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact (cuspForms K n).add_mem (ha hφ) (hb hφ)
theorem automorphicForms_le_archSmooth : automorphicForms K n ≤ archSmooth K n :=
  fun _ hφ => hφ.isSmooth.1
variable (K n) in

def uActionAF : UEnv K n →ₐ[ℝ] Module.End ℂ (automorphicForms K n) where
  toFun u := LinearMap.codRestrict (automorphicForms K n)
    ((archSmooth K n).subtype ∘ₗ AutomorphicForm.uAction u ∘ₗ
      Submodule.inclusion automorphicForms_le_archSmooth) fun φ => φ.2.uAction u
  map_one' := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction 1 _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = φ
    rw [map_one]; rfl)
  map_mul' u v := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction (u * v) _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) =
      ((AutomorphicForm.uAction u (AutomorphicForm.uAction v _) : archSmooth K n) :
        AdelicGLn.AdelicGL K n → ℂ)
    rw [map_mul]; rfl)
  map_zero' := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction 0 _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = 0
    rw [map_zero]; rfl)
  map_add' u v := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction (u + v) _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = _
    rw [map_add]; rfl)
  commutes' r := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction (algebraMap ℝ (UEnv K n) r) _ : archSmooth K n) :
      AdelicGLn.AdelicGL K n → ℂ) = _
    rw [AlgHom.commutes]; rfl)
@[simp] theorem coe_uActionAF (u : UEnv K n) (φ : automorphicForms K n) :
    ((uActionAF K n u φ : automorphicForms K n) : AdelicGLn.AdelicGL K n → ℂ) =
      ((AutomorphicForm.uAction u ⟨φ, φ.2.isSmooth.1⟩ : archSmooth K n) :
        AdelicGLn.AdelicGL K n → ℂ) := rfl
variable (K n) in

def uActionCusp : UEnv K n →ₐ[ℝ] Module.End ℂ (cuspForms K n) where
  toFun u := LinearMap.codRestrict (cuspForms K n)
    ((archSmooth K n).subtype ∘ₗ AutomorphicForm.uAction u ∘ₗ
      Submodule.inclusion (cuspForms_le_automorphicForms.trans automorphicForms_le_archSmooth))
    fun φ => mem_cuspForms_uAction u φ.2
  map_one' := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction 1 _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = φ
    rw [map_one]; rfl)
  map_mul' u v := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction (u * v) _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) =
      ((AutomorphicForm.uAction u (AutomorphicForm.uAction v _) : archSmooth K n) :
        AdelicGLn.AdelicGL K n → ℂ)
    rw [map_mul]; rfl)
  map_zero' := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction 0 _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = 0
    rw [map_zero]; rfl)
  map_add' u v := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction (u + v) _ : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) = _
    rw [map_add]; rfl)
  commutes' r := LinearMap.ext fun φ => Subtype.ext (by
    show ((AutomorphicForm.uAction (algebraMap ℝ (UEnv K n) r) _ : archSmooth K n) :
      AdelicGLn.AdelicGL K n → ℂ) = _
    rw [AlgHom.commutes]; rfl)
@[simp] theorem coe_uActionCusp (u : UEnv K n) (φ : cuspForms K n) :
    ((uActionCusp K n u φ : cuspForms K n) : AdelicGLn.AdelicGL K n → ℂ) =
      ((AutomorphicForm.uAction u ⟨φ, φ.2.1.isSmooth.1⟩ : archSmooth K n) :
        AdelicGLn.AdelicGL K n → ℂ) := rfl
section GK
variable (K n) in

def lieActionAF : (isExpLieAlgebra K n).lieSubalgebra →ₗ⁅ℝ⁆ Module.End ℂ (automorphicForms K n) where
  toFun X := uActionAF K n (UniversalEnvelopingAlgebra.ι ℝ X)
  map_add' X Y := by rw [map_add, map_add]
  map_smul' r X := by rw [map_smul, map_smul]; rfl
  map_lie' {X Y} := by
    rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
variable (K n) in

def lieActionCusp : (isExpLieAlgebra K n).lieSubalgebra →ₗ⁅ℝ⁆ Module.End ℂ (cuspForms K n) where
  toFun X := uActionCusp K n (UniversalEnvelopingAlgebra.ι ℝ X)
  map_add' X Y := by rw [map_add, map_add]
  map_smul' r X := by rw [map_smul, map_smul]; rfl
  map_lie' {X Y} := by
    rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
variable (K n) in

def gkModuleAF : (isExpLieAlgebra K n).GKModule (archCompact K n) (automorphicForms K n) :=
  IsExpLieAlgebra.GKModule.comap (isExpLieAlgebra K n) (gkModule K n) (Submodule.inclusion automorphicForms_le_smoothKZ)
    (Submodule.inclusion_injective _) (lieActionAF K n) (archCompactRep K n)
    (fun _ _ => Subtype.ext rfl) (fun _ _ => Subtype.ext rfl)
variable (K n) in

def gkModuleCusp : (isExpLieAlgebra K n).GKModule (archCompact K n) (cuspForms K n) :=
  IsExpLieAlgebra.GKModule.comap (isExpLieAlgebra K n) (gkModule K n)
    (Submodule.inclusion (cuspForms_le_automorphicForms.trans automorphicForms_le_smoothKZ))
    (Submodule.inclusion_injective _) (lieActionCusp K n) (archCompactRepCusp K n)
    (fun _ _ => Subtype.ext rfl) (fun _ _ => Subtype.ext rfl)
end GK
end AutomorphicForm
end
end GroundTheory.Automorphic


