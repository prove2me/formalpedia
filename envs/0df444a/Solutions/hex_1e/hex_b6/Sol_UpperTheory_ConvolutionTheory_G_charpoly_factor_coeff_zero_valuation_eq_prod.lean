-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.G.charpoly_factor_coeff_zero_valuation_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:24.604555+00:00
-- url     : https://prove2.me/submissions/b0398bf7-726a-444f-85e0-baedc07b3f5d

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Definitions.hex_59.hex_62.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_CharpolyFactorCoeffZeroValuationEqProd
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_f3.hex_c5.Thm_GroundTheory_Automorphic_GLnLocal_mem_iwahori_iff
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_GLnLocal_valuation_uniformizer_pos
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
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
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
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
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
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


section
open PositivityTheory.Rg.Tf.Geo
open Polynomial
namespace UpperTheory.ConvolutionTheory.G.TA1
private lemma ext_val {k K Γ : Type*} [Field k] [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation k Γ) (f : k →+* K) :
    ∃ B : ValuationSubring K, (B.valuation.comap f).IsEquiv v := by
  obtain ⟨B, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (f.comp v.valuationSubring.subtype)
  refine ⟨B, Valuation.isEquiv_iff_val_le_one.mpr fun {x} => ?_⟩
  rw [Valuation.comap_apply, B.valuation_le_one_iff]
  refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
  by_contra hc
  push Not at hc
  have hx0 : x ≠ 0 := by rintro rfl; simp at hc
  have hi : v x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc
  have hu : IsUnit (((f.comp v.valuationSubring.subtype).codRestrict B.toSubring h) ⟨x⁻¹, hi.le⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, Subtype.ext (by simp [hx0])⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp (hl.1 _ hu)
  have hy' : x⁻¹ * (y : k) = 1 := congrArg Subtype.val hy
  have : (y : k) = x := by field_simp at hy'; exact hy'
  have h2 : v (y : k) ≤ 1 := y.2
  rw [this] at h2
  exact absurd hc (not_lt.mpr h2)
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {n : ℕ}
private lemma prod_lt {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → K) (h : ∀ i, w (f i) ≤ 1) (i : ι)
    (hi : w (f i) < 1) : w (∏ j, f j) < 1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_prod]
  exact mul_lt_one_of_lt_of_le hi (Finset.prod_le_one' fun j _ => h j)
private lemma det_sub (M : Matrix (Fin n) (Fin n) K) (h1 : ∀ i j, w (M i j) ≤ 1)
    (h2 : ∀ i j, j < i → w (M i j) < 1) : w (M.det - ∏ i, M i i) < 1 := by
  rw [Matrix.det_apply', ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
    add_sub_cancel_left]
  refine w.map_sum_lt one_ne_zero fun σ hσ => ?_
  have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
  have : ∃ i, i < σ i := by
    by_contra hc
    push Not at hc
    apply hσ1
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => ((σ i : Fin n) : ℕ))
      (g := fun i : Fin n => (i : ℕ)) (fun i _ => hc i)).mp (Equiv.sum_comp σ (fun i : Fin n => (i : ℕ)))
    ext i
    simpa using this i (Finset.mem_univ i)
  obtain ⟨i, hi⟩ := this
  rw [map_mul]
  have hs : w ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]
  exact prod_lt w _ (fun j => h1 _ _) i (h2 _ _ hi)
private lemma scaled (t : Fin n → K) (ht0 : ∀ i, t i ≠ 0) (hinj : Function.Injective fun i => w (t i))
    (u : Matrix (Fin n) (Fin n) K) (h1 : ∀ i j, w (u i j) ≤ 1) (h2 : ∀ i j, j < i → w (u i j) < 1)
    (h3 : ∀ i, w (u i i) = 1) (i : Fin n) :
    ∃ D : K, D ≠ 0 ∧ ∀ y : K, w y = 1 →
      (w (y - u i i) = 1 → w ((Matrix.diagonal t * u).charpoly.eval (t i * y)) = w D) ∧
      (y = u i i → w ((Matrix.diagonal t * u).charpoly.eval (t i * y)) < w D) := by
  classical
  let d : Fin n → K := fun j => if w (t j) < w (t i) then t i else t j
  have hd0 : ∀ j, d j ≠ 0 := fun j => by simp only [d]; split_ifs <;> exact ht0 _
  have hwt : ∀ j, 0 < w (t j) := fun j => by simpa [pos_iff_ne_zero] using ht0 j
  have hwd : ∀ j, 0 < w (d j) := fun j => by simpa [pos_iff_ne_zero] using hd0 j
  have hdi : ∀ j, w (t i / d j) ≤ 1 := fun j => by
    rw [map_div₀, div_le_one₀ (hwd j)]
    simp only [d]; split_ifs with h
    · exact le_rfl
    · exact not_lt.mp h
  have hdj : ∀ j, w (t j / d j) ≤ 1 := fun j => by
    rw [map_div₀, div_le_one₀ (hwd j)]
    simp only [d]; split_ifs with h
    · exact h.le
    · exact le_rfl
  refine ⟨∏ j, d j, Finset.prod_ne_zero_iff.mpr fun j _ => hd0 j, fun y hy => ?_⟩
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun j l =>
    (if j = l then t i / d j * y else 0) - t j / d j * u j l
  have hM : Matrix.scalar (Fin n) (t i * y) - Matrix.diagonal t * u = Matrix.diagonal d * M := by
    ext j l
    have := hd0 j
    simp only [M, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.of_apply]
    split_ifs
    · field_simp
    · field_simp; ring
  have hb : ∀ j l, w (t j / d j * u j l) ≤ 1 := fun j l => by
    rw [map_mul]; exact mul_le_one' (hdj j) (h1 j l)
  have hM1 : ∀ j l, w (M j l) ≤ 1 := fun j l => by
    refine w.map_sub_le ?_ (hb j l)
    split_ifs
    · rw [map_mul, hy, mul_one]; exact hdi j
    · simp
  have hM2 : ∀ j l, l < j → w (M j l) < 1 := fun j l h => by
    simp only [M, Matrix.of_apply, if_neg h.ne', zero_sub, Valuation.map_neg, map_mul]
    rw [mul_comm]; exact mul_lt_one_of_lt_of_le (h2 j l h) (hdj j)
  have hMi : M i i = y - u i i := by
    have := ht0 i
    simp [M, d, this]
  have hM3 : ∀ j, j ≠ i → w (M j j) = 1 := fun j hj => by
    have hne : w (t j) ≠ w (t i) := fun h => hj (hinj h)
    simp only [M, Matrix.of_apply, if_true, d]
    split_ifs with h
    · rw [div_self (ht0 i), one_mul, w.map_sub_eq_of_lt_left, hy]
      rw [hy, map_mul, h3, mul_one, map_div₀, div_lt_one₀ (hwt i)]; exact h
    · have h' : w (t i) < w (t j) := lt_of_le_of_ne (not_lt.mp h) hne.symm
      rw [div_self (ht0 j), one_mul, w.map_sub_eq_of_lt_right, h3]
      rw [h3, map_mul, hy, mul_one, map_div₀, div_lt_one₀ (hwt j)]; exact h'
  have hD : 0 < w (∏ j, d j) := by
    simpa [pos_iff_ne_zero, Finset.prod_ne_zero_iff] using hd0
  have hk := det_sub w M hM1 hM2
  rw [Matrix.eval_charpoly, hM, Matrix.det_mul, Matrix.det_diagonal, map_mul]
  constructor
  · intro h
    have hp : w (∏ j, M j j) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hj : j = i
      · rw [hj, hMi, h]
      · exact hM3 j hj
    have : w M.det = 1 := by
      rw [← hp] at hk ⊢
      exact w.map_eq_of_sub_lt hk
    rw [this, mul_one]
  · intro h
    have hp : ∏ j, M j j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hMi, h, sub_self])
    rw [hp, sub_zero] at hk
    exact mul_lt_of_lt_one_right hD hk
private lemma exists_unit [IsAlgClosed K] (c : K) (hc : w c = 1) : ∃ y, w y = 1 ∧ w (y - c) = 1 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X * (X - C c) - 1 : K[X]) (by
    have : (X * (X - C c) - 1 : K[X]).degree = 2 := by compute_degree!
    rw [this]; decide)
  have h : w y * w (y - c) = 1 := by
    rw [← map_mul]
    have : y * (y - c) = 1 := by simpa [sub_eq_zero] using hy
    rw [this, map_one]
  have h1 : w y = 1 := by
    rcases lt_trichotomy (w y) 1 with h' | h' | h'
    · rw [w.map_sub_eq_of_lt_right (by rwa [hc]), hc, mul_one] at h; exact h
    · exact h'
    · rw [w.map_sub_eq_of_lt_left (by rwa [hc])] at h
      exact absurd h (one_lt_mul'' h' h').ne'
  exact ⟨y, h1, by simpa [h1] using h⟩
private lemma exists_root [IsAlgClosed K] (t : Fin n → K) (ht0 : ∀ i, t i ≠ 0)
    (hinj : Function.Injective fun i => w (t i))
    (u : Matrix (Fin n) (Fin n) K) (h1 : ∀ i j, w (u i j) ≤ 1) (h2 : ∀ i j, j < i → w (u i j) < 1)
    (h3 : ∀ i, w (u i i) = 1) (i : Fin n) :
    ∃ r ∈ (Matrix.diagonal t * u).charpoly.roots, w r = w (t i) := by
  by_contra hc
  push Not at hc
  obtain ⟨D, -, hD⟩ := scaled w t ht0 hinj u h1 h2 h3 i
  obtain ⟨y, hy, hy'⟩ := exists_unit w (u i i) (h3 i)
  have e1 := (hD y hy).1 hy'
  have e2 := (hD _ (h3 i)).2 rfl
  have key : ∀ z : K, w z = 1 → w ((Matrix.diagonal t * u).charpoly.eval (t i * z)) =
      ((Matrix.diagonal t * u).charpoly.roots.map fun r => max (w (t i)) (w r)).prod := fun z hz => by
    rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic _), map_multiset_prod,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r hr => ?_
    have hz' : w (t i * z) = w (t i) := by rw [map_mul, hz, mul_one]
    rcases lt_or_gt_of_ne (hc r hr) with h | h
    · rw [Function.comp_apply, w.map_sub_eq_of_lt_left (by rwa [hz']), hz', max_eq_left h.le]
    · rw [Function.comp_apply, w.map_sub_eq_of_lt_right (by rwa [hz']), max_eq_right h.le]
  rw [key _ hy] at e1
  rw [key _ (h3 i), e1] at e2
  exact lt_irrefl _ e2
private lemma main [IsAlgClosed K] (t : Fin n → K) (ht0 : ∀ i, t i ≠ 0)
    (hinj : Function.Injective fun i => w (t i))
    (u : Matrix (Fin n) (Fin n) K) (h1 : ∀ i j, w (u i j) ≤ 1) (h2 : ∀ i j, j < i → w (u i j) < 1)
    (h3 : ∀ i, w (u i i) = 1) (p : K[X]) (hp : p.Monic) (hd : p ∣ (Matrix.diagonal t * u).charpoly) :
    ∃ J : Finset (Fin n), J.card = p.natDegree ∧ w (p.coeff 0) = w (∏ i ∈ J, t i) := by
  classical
  choose r hr hrw using exists_root w t ht0 hinj u h1 h2 h3
  have hri : Function.Injective r := fun i j h => hinj (by simp only [← hrw, h])
  have hle : (Finset.univ.val.map r) ≤ (Matrix.diagonal t * u).charpoly.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.nodup.map hri)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hr i
  have heq : (Finset.univ.val.map r) = (Matrix.diagonal t * u).charpoly.roots := by
    refine Multiset.eq_of_le_of_card_le hle ?_
    have := card_roots' (Matrix.diagonal t * u).charpoly
    simpa using this
  have hpl : p.roots ≤ Finset.univ.val.map r :=
    heq ▸ roots.le_of_dvd (Matrix.charpoly_monic _).ne_zero hd
  have hJ : p.roots = (Finset.univ.filter fun i => r i ∈ p.roots).val.map r := by
    refine (Multiset.Nodup.ext (Multiset.nodup_of_le hpl (Finset.univ.nodup.map hri))
      ((Finset.nodup _).map hri)).mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hpl hx)
      exact Multiset.mem_map.mpr ⟨i, by simpa using hx, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
      simpa using hi
  refine ⟨Finset.univ.filter fun i => r i ∈ p.roots, ?_, ?_⟩
  · rw [(IsAlgClosed.splits p).natDegree_eq_card_roots]
    conv_rhs => rw [hJ]
    rw [Multiset.card_map]; rfl
  · rw [(IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic hp, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul, map_prod]
    conv_lhs => rw [hJ]
    rw [← Finset.prod_eq_multiset_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => hrw i
end UpperTheory.ConvolutionTheory.G.TA1
end

set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo
open Polynomial
open UpperTheory.ConvolutionTheory.G.TA1 GroundTheory.Automorphic
namespace UpperTheory.ConvolutionTheory.G
theorem _root_.solution :
    A1 := by
  intro k _ _ _ _ n μ hμ a ha b hb p hp hd
  obtain ⟨h1, h2, h3⟩ := (GLnLocal.mem_iwahori_iff k n).mp ((GLnLocal.iwahori k n).mul_mem hb ha)
  let f : k →+* AlgebraicClosure k := algebraMap _ _
  obtain ⟨B, hB⟩ := ext_val (ValuativeRel.valuation k) f
  have hd' : p ∣ (Matrix.diagonal (fun i => (GLnLocal.uniformizer k : k) ^ μ i) *
      ((b * a : GL (Fin n) k) : Matrix (Fin n) (Fin n) k)).charpoly := by
    rwa [Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Cartan.coe_diagPow,
      Matrix.mul_assoc, ← Units.val_mul] at hd
  have hπ := Cartan.uniformizer_ne_zero k
  obtain ⟨J, hJ, hv⟩ := main B.valuation (fun i => f ((GLnLocal.uniformizer k : k) ^ μ i))
    (fun i => (map_ne_zero f).mpr (zpow_ne_zero _ hπ))
    (fun i j h => by
      have h' := (hB.eq_iff).mp h
      simp only [map_zpow₀] at h'
      exact hμ (zpow_right_injective₀ (GLnLocal.valuation_uniformizer_pos k)
        (GLnLocal.valuation_uniformizer_lt_one k).ne h'))
    (((b * a : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).map f)
    (fun i j => (hB.le_one_iff_le_one).mpr (h1 i j))
    (fun i j h => (hB.lt_one_iff_lt_one).mpr (h2 i j h))
    (fun i => (hB.eq_one_iff_eq_one).mpr (h3 i)) (p.map f) (hp.map f) (by
      have := Polynomial.map_dvd f hd'
      rwa [← Matrix.charpoly_map, Matrix.map_mul, Matrix.diagonal_map (map_zero f)] at this)
  refine ⟨J, by rw [hJ, natDegree_map], ?_⟩
  rw [coeff_map, ← map_prod] at hv
  simp only [Cartan.coe_diagPow, Matrix.diagonal_apply_eq]
  exact (hB.eq_iff).mp hv
end UpperTheory.ConvolutionTheory.G
