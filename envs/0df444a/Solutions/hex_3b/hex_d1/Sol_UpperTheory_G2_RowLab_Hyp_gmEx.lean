-- Prove2me | solution 1 for UpperTheory.G2.RowLab.Hyp.gmEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:35.473608+00:00
-- url     : https://prove2.me/submissions/8ba4fa83-3d46-4c08-945a-5d4840abf9cf

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_7a.hex_14.Def_Formalism_LocalToGlobal_CharacterGerms_RestNonneg
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsMulInvolutionAddOneMemPow
import Definitions.hex_cd.hex_d4.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowLab
import Theorems.hex_e6.hex_39.Thm_UpperTheory_G2_RowLab_Hyp_ge_half
import Theorems.hex_a1.hex_26.Thm_UpperTheory_G2_RowLab_Hyp_exists_half
import Theorems.hex_b7.hex_ff.Thm_UpperTheory_G2_RowLab_Hyp_exists_root
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_8e.hex_92.Thm_Formalism_L2_FormalSeriesBounds_ge_of_isIntegral
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_12.hex_af.Thm_Formalism_L2_Pj_embK_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open scoped BigOperators
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open UpperTheory UpperTheory.G2 UpperTheory.G2.RowLab UpperTheory.G2.RowLab.Hyp
namespace UpperTheory.G2.RowLab.Hyp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : Level H)
    (c : Coeff l), GmExSt c := by
  intro E _ _ _ H l c T io C _ _ V ι _ hc h2 Orb d _ tau hd hd0 _ hconj hfrob hsep
  have hint : ∀ τ x, V.Ge 0 (emA3 io ι τ x) := fun τ x =>
    ge_of_isIntegral V (map_isIntegral_int (emA3 io ι τ) (Algebra.IsIntegral.isIntegral x))
  have hbar : ∀ (τ : E →+* ℂ) (x : 𝓞 E),
      emA3 io ι (ComplexEmbedding.conjugate τ) x = emA3 io ι τ (H.bar x) := by
    intro τ x
    have : embK c (ComplexEmbedding.conjugate τ) x = embK c τ (H.bar x) := by
      apply Subtype.ext
      rw [embK_coe, embK_coe, H.bar_eq, IsCMField.complexEmbedding_complexConj]
      rfl
    unfold emA3
    simp only [RingHom.comp_apply]
    rw [this]
  have hbb : ∀ x, H.bar (H.bar x) = x := by
    intro x
    apply RingOfIntegers.ext
    simp [H.bar_eq]
  have key := fun o => exists_root V hc h2 (fun a => emA3 io ι (tau o a)) (fun a x => hint _ x) hd
    (H.bar : 𝓞 E →+* 𝓞 E) hbb (fun a x => by rw [← hconj]; exact hbar _ x) (hfrob o)
    (hsep (o, 0) (o, hd) (fun h => hd0 (Prod.mk.inj h).2.symm))
  choose ζ hζ1 hζ2 using key
  refine ⟨fun o a => !![1, 2⁻¹; ζ o a, -(ζ o a * 2⁻¹)], fun o N => ?_, fun o a s s' => ?_⟩
  · obtain ⟨z, hz⟩ := hζ2 o N
    obtain ⟨k, hk⟩ := exists_half h2 N
    refine ⟨!![1, (k : 𝓞 E); z, -(z * k)], fun a r s => ?_⟩
    have h4 := (((ge_half h2).mul_int (hz a)).add ((hint (tau o a) z).mul_int hk)).neg
    fin_cases r <;> fin_cases s
    · simpa using VF.Ge.zero _
    · simpa using hk
    · simpa using hz a
    · convert h4 using 1
      simp
      ring
  · have h := hζ1 o a
    fin_cases s <;> fin_cases s' <;> simp [Fin.sum_univ_two]
    · rw [h]; simp
    · linear_combination (-2⁻¹ : C) * h
    · linear_combination (-2⁻¹ : C) * h
    · linear_combination (4⁻¹ : C) * h
end UpperTheory.G2.RowLab.Hyp
