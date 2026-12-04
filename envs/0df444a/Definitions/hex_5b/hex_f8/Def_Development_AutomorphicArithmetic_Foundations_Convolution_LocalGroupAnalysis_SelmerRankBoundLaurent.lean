-- Prove2me | Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T22:48:57.691234+00:00
-- url     : https://prove2.me/theorems/5bf8871b-c1e4-57c1-a17c-c112c06e7c17
-- title:
--   Selmer Rank Bound Laurent
-- statement:
--   Definitions and structural lemmas for Selmer Rank Bound Laurent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/SelmerRankBoundLaurent.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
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
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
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
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_82.hex_a2.Thm_UpperTheory_ConvolutionTheory_T4_coe_cen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalProjection.ccStar_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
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
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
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
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] UpperTheory.ConvolutionTheory.T4.coe_cen


set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G
open scoped ENNReal NumberField.AdeleRing
namespace UpperTheory.ConvolutionTheory.T4
section
abbrev Pl (K : Type) [Field K] : Type := HeightOneSpectrum (𝓞 K)
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
abbrev GA : Type := AdelicGLn.AdelicGL K n
abbrev pI : GA K n →* GL (Fin n) (InfiniteAdeleRing K) := mapGL n (RingHom.fst _ _)
def pF (v : Pl K) : GA K n →* GL (Fin n) (v.adicCompletion K) where
  toFun := finAt v
  map_one' := Units.ext (by ext a b; simp only [finAt_apply, Units.val_one, Matrix.one_apply]; split_ifs <;> rfl)
  map_mul' := finAt_mul v
abbrev KF (v : Pl K) : Subgroup (GL (Fin n) (v.adicCompletion K)) := GLnLocal.integralGL (v.adicCompletion K) n
abbrev zA (s : ℝ) : GA K n := centralSection K n ⟨Real.exp s, Real.exp_pos s⟩
variable {K n}
abbrev TA (γ : GL (Fin n) K) : Subgroup (GA K n) := Subgroup.centralizer {AdelicGLn.diagonal K n γ}
abbrev TI (γ : GL (Fin n) K) : Subgroup (GL (Fin n) (InfiniteAdeleRing K)) :=
  Subgroup.centralizer {pI K n (AdelicGLn.diagonal K n γ)}
abbrev TF (γ : GL (Fin n) K) (v : Pl K) : Subgroup (GL (Fin n) (v.adicCompletion K)) :=
  Subgroup.centralizer {pF K n v (AdelicGLn.diagonal K n γ)}
abbrev EulT [MeasurableSpace (GL (Fin n) (InfiniteAdeleRing K))] [∀ v : Pl K, MeasurableSpace (GL (Fin n) (v.adicCompletion K))]
    (γ : GL (Fin n) K) (ν : Measure (TA γ)) (νi : Measure (TI γ)) (nv : ∀ v : Pl K, Measure (TF γ v)) (b : NNReal)
    (S : Finset (Pl K)) : Prop :=
  Eul (cen (pI K n) (AdelicGLn.diagonal K n γ)) (fun v => cen (pF K n v) (AdelicGLn.diagonal K n γ))
    (fun v => (KF K n v).comap (TF γ v).subtype) ν νi nv b S
def FF (γ : GL (Fin n) K) (Φ : GA K n → ℂ) (x : GA K n) : ℂ :=
  ∫ s : ℝ, Φ (zA K n s * (x⁻¹ * AdelicGLn.diagonal K n γ * x))
end
section
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E] (n : ℕ)
variable (F) in

abbrev infMap : InfiniteAdeleRing F →+* InfiniteAdeleRing E :=
  GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap (K := F) (L := E)
abbrev pE (v : Pl F) : GA E n →* GL (Fin n) (CompletionsOver E v) := mapGL n (atFin v)
def KE (v : Pl F) : Subgroup (GL (Fin n) (CompletionsOver E v)) where
  carrier := unitSet E n v
  one_mem' w := by rw [map_one]; exact one_mem _
  mul_mem' {a b} ha hb w := by rw [map_mul]; exact mul_mem (ha w) (hb w)
  inv_mem' {a} ha w := by rw [map_inv]; exact inv_mem (ha w)
variable {E n}
def FE (σ : E ≃ₐ[F] E) (δ : GL (Fin n) E) (Φ : GA E n → ℂ) (x : GA E n) : ℂ :=
  ∫ s : ℝ, Φ (zA E n s * (x⁻¹ * AdelicGLn.diagonal E n δ * mapGL n (galAd σ) x))
end
def QSub : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (T : Type) [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [T2Space T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]
    (H : Subgroup G), IsClosed (H : Set G) → ∀ (μ : Measure H) (j : T →* H) (ν : Measure T), Pair μ j ν →
    ∀ Φ : H → ℂ, Measurable Φ → (∀ t g, Φ (j t * g) = Φ g) →
      quotInt μ (fun x : H => (x : G)) (fun t => (j t : G)) ν Φ = qI μ j ν Φ
def RPF : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), RP (pI K n) (pF K n) (KF K n)
def RPE : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ),
    RP (pI E n) (fun v : Pl F => pE E n v) (fun v => KE E n v)
def Compat : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ),
    (∀ g, pI E n (mapGL n (galAd σ) g) = mapGL n (galInf σ) (pI E n g)) ∧
    (∀ (v : Pl F) g, pE E n v (mapGL n (galAd σ) g) = mapGL n (galFin σ v) (pE E n v g)) ∧
    (∀ g, pI E n (mapGL n (adeleMap F E) g) = mapGL n (infMap F E) (pI F n g)) ∧
    (∀ (v : Pl F) g, pE E n v (mapGL n (adeleMap F E) g) = mapGL n (incFin E v) (pF F n v g)) ∧
    (∀ g, mapGL n (galAd σ) (mapGL n (adeleMap F E) g) = mapGL n (adeleMap F E) g) ∧
    (∀ g, mapGL n (galInf σ) (mapGL n (infMap F E) g) = mapGL n (infMap F E) g) ∧
    (∀ δ, mapGL n (galAd σ) (AdelicGLn.diagonal E n δ) = AdelicGLn.diagonal E n (sigmaGL σ δ)) ∧
    ∀ γ, mapGL n (adeleMap F E) (AdelicGLn.diagonal F n γ) = AdelicGLn.diagonal E n (incl γ)
def GalCont : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ),
    Continuous (mapGL n (galAd σ)) ∧ Continuous (mapGL n (galInf σ)) ∧ ∀ v : Pl F, Continuous (mapGL n (galFin σ v))
def LocEmb : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ),
    IsClosedEmbedding (mapGL n (infMap F E)) ∧ ∀ v : Pl F, IsClosedEmbedding (mapGL n (incFin E v))
def UnitIff : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (v : Pl F) (t : GL (Fin n) (v.adicCompletion F)),
    mapGL n (incFin E v) t ∈ unitSet E n v ↔ t ∈ KF F n v
def CentLoc : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (s : {r : ℝ // 0 < r}),
    (∃ r : (InfiniteAdeleRing K)ˣ, ∀ g : GL (Fin n) (InfiniteAdeleRing K),
      ((pI K n (centralSection K n s) * g : GL (Fin n) (InfiniteAdeleRing K)) : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) =
        (r : InfiniteAdeleRing K) • (g : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K))) ∧
    (∀ g, pI K n (centralSection K n s) * g = g * pI K n (centralSection K n s)) ∧
    (∀ v : Pl K, pF K n v (centralSection K n s) = 1) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra F K] (v : Pl F), pE K n v (centralSection K n s) = 1
def CentBC : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (s : {r : ℝ // 0 < r}),
    mapGL n (adeleMap F E) (centralSection F n s) = centralSection E n (s ^ Module.finrank F E)
def ZNorm : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
    (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    ∀ (s : ℝ) (δ : GL (Fin n) (InfiniteAdeleRing E)),
      twNorm (mapGL n (galInf σ)) (Module.finrank F E) (pI E n (zA E n s) * δ) =
        mapGL n (infMap F E) (pI F n (zA F n s)) * twNorm (mapGL n (galInf σ)) (Module.finrank F E) δ
def LocNorm : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
    (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    ∀ (δ : GL (Fin n) E) (γ : GL (Fin n) F), normGL σ δ = incl γ →
      twNorm (mapGL n (galInf σ)) (Module.finrank F E) (pI E n (AdelicGLn.diagonal E n δ)) =
        mapGL n (infMap F E) (pI F n (AdelicGLn.diagonal F n γ)) ∧
      ∀ v : Pl F, twNorm (mapGL n (galFin σ v)) (Module.finrank F E) (pE E n v (AdelicGLn.diagonal E n δ)) =
        mapGL n (incFin E v) (finAt v (AdelicGLn.diagonal F n γ))
def SepLoc : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (γ : GL (Fin n) F), IsRegSemisimple γ →
    (pI F n (AdelicGLn.diagonal F n γ)).val.charpoly.Separable ∧
    (∀ s : ℝ, (pI F n (zA F n s) * pI F n (AdelicGLn.diagonal F n γ)).val.charpoly.Separable) ∧
    ∀ v : Pl F, (finAt v (AdelicGLn.diagonal F n γ)).val.charpoly.Separable
def TComm : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (γ : GL (Fin n) F), IsRegSemisimple γ →
    (∀ s t : TA γ, s * t = t * s) ∧ (∀ s t : TI γ, s * t = t * s) ∧ (∀ v : Pl F, ∀ s t : TF γ v, s * t = t * s) ∧
    ∀ γ₁ : G1 F n, (γ₁ : GA F n) = AdelicGLn.diagonal F n γ → ∀ s t : Subgroup.centralizer {γ₁}, s * t = t * s
def Triv : Prop := ∀ (F : Type) [Field F] [NumberField F],
    galInf (1 : F ≃ₐ[F] F) = RingHom.id _ ∧ infMap F F = RingHom.id _ ∧
    ∀ v : Pl F, galFin (1 : F ≃ₐ[F] F) v = RingHom.id _ ∧ Function.Bijective (incFin F v)
def BoundE : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
    (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    ∀ (δ : GL (Fin n) (InfiniteAdeleRing E)) (D : Set (GL (Fin n) (InfiniteAdeleRing E))), IsCompact D →
      ∃ B : Set ℝ, IsCompact B ∧ ∀ s x, pI E n (zA E n s) * (x⁻¹ * δ * mapGL n (galInf σ) x) ∈ D → s ∈ B
def InfF : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∀ γ : GL (Fin n) (InfiniteAdeleRing F),
    (∀ D : Set (GL (Fin n) (InfiniteAdeleRing F)), IsCompact D →
      ∃ B : Set ℝ, IsCompact B ∧ ∀ s x, pI F n (zA F n s) * (x⁻¹ * γ * x) ∈ D → s ∈ B) ∧
    (γ.val.charpoly.Separable → ∀ D : Set (GL (Fin n) (InfiniteAdeleRing F)), IsCompact D →
      ∃ C, IsCompact C ∧ ∀ x, x⁻¹ * γ * x ∈ D → ∃ t, t * γ = γ * t ∧ ∃ y ∈ C, x = t * y)
def SelmerRankBoundLaurent : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∀ γ : GL (Fin n) F, IsRegSemisimple γ →
    ∀ᶠ v : Pl F in cofinite, ∀ x : GL (Fin n) (v.adicCompletion F),
      x⁻¹ * finAt v (AdelicGLn.diagonal F n γ) * x ∈ KF F n v ↔
      ∃ t, t * finAt v (AdelicGLn.diagonal F n γ) = finAt v (AdelicGLn.diagonal F n γ) * t ∧ ∃ y ∈ KF F n v, x = t * y
def Spl : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
    (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    (∃ e : G1 E n × {r : ℝ // 0 < r} ≃ₜ* GA E n, ∀ x, e x = (x.1 : GA E n) * mapGL n (adeleMap F E) (centralSection F n x.2)) ∧
    ∀ (γ : GL (Fin n) F) (γ₁ : G1 F n), (γ₁ : GA F n) = AdelicGLn.diagonal F n γ →
      (∃ e : Subgroup.centralizer {γ₁} × {r : ℝ // 0 < r} ≃ₜ* TA γ,
        ∀ x, (e x : GA F n) = ((x.1 : G1 F n) : GA F n) * centralSection F n x.2) ∧
      ∃ j : Subgroup.centralizer {γ₁} →* G1 E n, IsClosedEmbedding j ∧
        ∀ t, (j t : GA E n) = mapGL n (adeleMap F E) ((t : G1 F n) : GA F n)
def Glob : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
    (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    ∀ (μE : Measure (G1 E n)) (μF : Measure (G1 F n)), μE.IsHaarMeasure → μF.IsHaarMeasure →
    ∃ (μE' : Measure (GA E n)) (μF' : Measure (GA F n)), Uni μE' ∧ Uni μF' ∧
      ∀ (γ : GL (Fin n) F) (γ₁ : G1 F n), (γ₁ : GA F n) = AdelicGLn.diagonal F n γ → IsRegSemisimple γ →
      ∀ ν : Measure (Subgroup.centralizer {γ₁}), ν.IsHaarMeasure → ∃ ν' : Measure (TA γ), ν'.IsHaarMeasure ∧
        (∀ Φ : GA F n → ℂ, Measurable (FF γ Φ) →
          quotInt μF id (fun t : Subgroup.centralizer {γ₁} => (t : G1 F n)) ν (fun x => avg Φ (x⁻¹ * γ₁ * x)) =
            qI μF' (TA γ).subtype ν' (FF γ Φ)) ∧
        ∀ δ : GL (Fin n) E, normGL σ δ = incl γ → ∀ Φ : GA E n → ℂ, Measurable (FE σ δ Φ) →
          quotInt μE (fun x : G1 E n => (x : GA E n))
            (fun t : Subgroup.centralizer {γ₁} => mapGL n (adeleMap F E) ((t : G1 F n) : GA F n)) ν
            (fun x => ext0 (avg Φ) ((x : GA E n)⁻¹ * AdelicGLn.diagonal E n δ * mapGL n (galAd σ) (x : GA E n))) =
            qI μE' ((mapGL n (adeleMap F E)).comp (TA γ).subtype) ν' (FE σ δ Φ)
def SideF : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n →
    ∀ [MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F))] [BorelSpace (GL (Fin n) (InfiniteAdeleRing F))]
      [∀ v : Pl F, MeasurableSpace (GL (Fin n) (v.adicCompletion F))] [∀ v : Pl F, BorelSpace (GL (Fin n) (v.adicCompletion F))]
      (μ : Measure (GA F n)) (μi : Measure (GL (Fin n) (InfiniteAdeleRing F))) (m : ∀ v : Pl F, Measure (GL (Fin n) (v.adicCompletion F))),
      Uni μ → μi.IsHaarMeasure → (∀ v, (m v).IsHaarMeasure) → ∀ γ : GL (Fin n) F, IsRegSemisimple γ →
      ∀ (ν : Measure (TA γ)) (νi : Measure (TI γ)) (nv : ∀ v : Pl F, Measure (TF γ v)),
      ν.IsHaarMeasure → νi.IsHaarMeasure → (∀ v, (nv v).IsHaarMeasure) → ∀ (S : Finset (Pl F)) (a b : NNReal), a ≠ 0 → b ≠ 0 →
      EulT γ ν νi nv b S → Eul (pI F n) (pF F n) (KF F n) μ μi m a S →
      ∀ (fi : GL (Fin n) (InfiniteAdeleRing F) → ℂ) (f : ∀ v : Pl F, GL (Fin n) (v.adicCompletion F) → ℂ),
      Continuous fi → HasCompactSupport fi → (∀ v, Continuous (f v)) →
      (∀ v ∉ S, f v = (KF F n v : Set _).indicator 1 ∧ ∀ x : GL (Fin n) (v.adicCompletion F),
        x⁻¹ * finAt v (AdelicGLn.diagonal F n γ) * x ∈ KF F n v ↔
        ∃ t, t * finAt v (AdelicGLn.diagonal F n γ) = finAt v (AdelicGLn.diagonal F n γ) * t ∧ ∃ y ∈ KF F n v, x = t * y) →
      Measurable (FF γ (tensF fi f)) ∧ qI μ (TA γ).subtype ν (FF γ (tensF fi f)) =
        ((a : ℝ) : ℂ) / ((b : ℝ) : ℂ) *
          (∫ s : ℝ, qI μi (TI γ).subtype νi fun x => fi (x⁻¹ * (pI F n (zA F n s) * pI F n (AdelicGLn.diagonal F n γ)) * x)) *
          ∏ v ∈ S, qI (m v) (TF γ v).subtype (nv v) fun x => f v (x⁻¹ * finAt v (AdelicGLn.diagonal F n γ) * x)
def SideE : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
    (∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    ∀ [MeasurableSpace (GL (Fin n) (InfiniteAdeleRing F))] [BorelSpace (GL (Fin n) (InfiniteAdeleRing F))]
      [∀ v : Pl F, MeasurableSpace (GL (Fin n) (v.adicCompletion F))] [∀ v : Pl F, BorelSpace (GL (Fin n) (v.adicCompletion F))]
      [MeasurableSpace (GL (Fin n) (InfiniteAdeleRing E))] [BorelSpace (GL (Fin n) (InfiniteAdeleRing E))]
      [∀ v : Pl F, MeasurableSpace (GL (Fin n) (CompletionsOver E v))] [∀ v : Pl F, BorelSpace (GL (Fin n) (CompletionsOver E v))]
      (μ : Measure (GA E n)) (μi : Measure (GL (Fin n) (InfiniteAdeleRing E))) (m : ∀ v : Pl F, Measure (GL (Fin n) (CompletionsOver E v))),
      Uni μ → μi.IsHaarMeasure → (∀ v, (m v).IsHaarMeasure) → ∀ γ : GL (Fin n) F, IsRegSemisimple γ →
      ∀ δ : GL (Fin n) E, normGL σ δ = incl γ →
      ∀ (ν : Measure (TA γ)) (νi : Measure (TI γ)) (nv : ∀ v : Pl F, Measure (TF γ v)),
      ν.IsHaarMeasure → νi.IsHaarMeasure → (∀ v, (nv v).IsHaarMeasure) → ∀ (S : Finset (Pl F)) (a b : NNReal), a ≠ 0 → b ≠ 0 →
      EulT γ ν νi nv b S → Eul (pI E n) (fun v : Pl F => pE E n v) (fun v => KE E n v) μ μi m a S →
      ∀ (φi : GL (Fin n) (InfiniteAdeleRing E) → ℂ) (φ : ∀ v : Pl F, GL (Fin n) (CompletionsOver E v) → ℂ),
      Continuous φi → HasCompactSupport φi → (∀ v, Continuous (φ v)) →
      (∀ v ∉ S, φ v = (unitSet E n v).indicator 1 ∧ ∀ x : GL (Fin n) (CompletionsOver E v),
        x⁻¹ * mapGL n (atFin v) (AdelicGLn.diagonal E n δ) * mapGL n (galFin σ v) x ∈ unitSet E n v ↔
        ∃ t : GL (Fin n) (v.adicCompletion F), t * finAt v (AdelicGLn.diagonal F n γ) = finAt v (AdelicGLn.diagonal F n γ) * t ∧
          ∃ y ∈ unitSet E n v, x = mapGL n (incFin E v) t * y) →
      Measurable (FE σ δ (tensE φi φ)) ∧ qI μ ((mapGL n (adeleMap F E)).comp (TA γ).subtype) ν (FE σ δ (tensE φi φ)) =
        ((a : ℝ) : ℂ) / ((b : ℝ) : ℂ) *
          (∫ s : ℝ, qI μi ((mapGL n (infMap F E)).comp (TI γ).subtype) νi fun x =>
            φi (x⁻¹ * (pI E n (zA E n s) * pI E n (AdelicGLn.diagonal E n δ)) * mapGL n (galInf σ) x)) *
          ∏ v ∈ S, qI (m v) ((mapGL n (incFin E v)).comp (TF γ v).subtype) (nv v) fun x =>
            φ v (x⁻¹ * pE E n v (AdelicGLn.diagonal E n δ) * mapGL n (galFin σ v) x)
end UpperTheory.ConvolutionTheory.T4


