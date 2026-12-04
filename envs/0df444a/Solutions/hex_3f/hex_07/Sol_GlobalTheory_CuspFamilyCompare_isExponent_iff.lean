-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.isExponent_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:40:24.9202+00:00
-- url     : https://prove2.me/submissions/aee9bef3-c71a-49bc-b07a-564f453fdc00

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_85.hex_2e.Thm_GlobalTheory_CuspFamilyCompare_cmHostUnit_add_conj_eq_one
import Theorems.hex_3a.hex_c7.Thm_GlobalTheory_CuspFamilyCompare_pairE_add
import Theorems.hex_aa.hex_d7.Thm_GlobalTheory_CuspFamilyCompare_pairE_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_42.hex_c4.Thm_GlobalTheory_ConstTan_IsJet_add
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_cmHostUnit_add_conj_eq_one
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] (g : ℕ) (ξ : Module.Dual ℤ X) (be : LinearMap.BilinForm ℤ X), (∀ y z, be y z = be z y) → (∀ (a : 𝓞 E) y z, be (a • y) z = be y (H.bar a • z)) → ∀ (ν : E) (j : ℤ), GlobalTheory.IndefiniteRowSideFullHecke.MonomialNorms.IsExponent g ξ be ν j ↔ ∃ χ : X × X →₀ ℤ, GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.ssNu E g ξ χ = ν ∧ GlobalTheory.IndefiniteRowSideFullHecke.SemisimplePairingSeparation.ssPair g be χ = j := by
  intro E _ _ _ H X _ _ g ξ be hs ha ν j
  classical
  have hw : H.w0 + H.bar H.w0 = 1 := cmHostUnit_add_conj_eq_one H
  have hw' : (H.w0 : E) + cc (H.w0 : E) = 1 := by
    have := congrArg (algebraMap (𝓞 E) E) hw
    rw [map_add, map_one] at this
    rw [cc, ← H.bar_eq]
    exact this
  have ccm : ∀ a b : E, cc (a * b) = cc a * cc b := fun a b => map_mul (IsCMField.complexConj E) a b
  have cca : ∀ a b : E, cc (a + b) = cc a + cc b := fun a b => map_add (IsCMField.complexConj E) a b
  have hbe : ∀ x, be x x = 2 * be x (H.w0 • x) := fun x => by
    have h1 : be x (H.bar H.w0 • x) = be x (H.w0 • x) := by rw [← ha, hs]
    calc be x x = be x ((H.w0 + H.bar H.w0) • x) := by rw [hw, one_smul]
      _ = _ := by rw [add_smul, map_add, h1]; ring
  let N : (X →₀ ℤ) →+ E := Finsupp.liftAddHom fun x => (zmultiplesHom E (MonomialNorms.nrm (MonomialNorms.pairE ξ x)))
  let B : (X →₀ ℤ) →+ ℚ := Finsupp.liftAddHom fun x => (zmultiplesHom ℚ (((be x x : ℤ) : ℚ) / 2))
  let N' : (X × X →₀ ℤ) →+ E := Finsupp.liftAddHom fun p => zmultiplesHom E
    (SemisimplePairingSeparation.pairE E ξ p.1 * cc (SemisimplePairingSeparation.pairE E ξ p.2) + cc (SemisimplePairingSeparation.pairE E ξ p.1) * SemisimplePairingSeparation.pairE E ξ p.2)
  let B' : (X × X →₀ ℤ) →+ ℚ := Finsupp.liftAddHom fun p => zmultiplesHom ℚ ((be p.1 p.2 : ℤ) : ℚ)
  have hN : ∀ n : X →₀ ℤ, ∑ x ∈ n.support, (n x : E) * MonomialNorms.nrm (MonomialNorms.pairE ξ x) = N n := fun n => by
    simp [N, Finsupp.sum]
  have hB : ∀ n : X →₀ ℤ, ∑ x ∈ n.support, (n x : ℚ) * (((be x x : ℤ) : ℚ) / 2) = B n := fun n => by
    simp [B, Finsupp.sum]
  have hN' : ∀ χ, SemisimplePairingSeparation.ssNu E g ξ χ = (g : E)⁻¹ * N' χ := fun χ => by simp [N', SemisimplePairingSeparation.ssNu, Finsupp.sum, mul_add]
  have hB' : ∀ χ, SemisimplePairingSeparation.ssPair g be χ = (g : ℚ)⁻¹ * B' χ := fun χ => by simp [B', SemisimplePairingSeparation.ssPair, Finsupp.sum]
  have k1 : ∀ n : X →₀ ℤ, ∃ χ, N' χ = N n ∧ B' χ = B n := fun n => by
    induction n using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add f f' h h' =>
      obtain ⟨a, a1, a2⟩ := h
      obtain ⟨b, b1, b2⟩ := h'
      exact ⟨a + b, by rw [map_add, map_add, a1, b1], by rw [map_add, map_add, a2, b2]⟩
    | single x m =>
      refine ⟨Finsupp.single (x, H.w0 • x) m, ?_, ?_⟩
      · simp only [N, N', Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, pairE_smul, MonomialNorms.nrm, ccm]
        congr 1
        show _ = SemisimplePairingSeparation.pairE E ξ x * cc (SemisimplePairingSeparation.pairE E ξ x)
        linear_combination (SemisimplePairingSeparation.pairE E ξ x * cc (SemisimplePairingSeparation.pairE E ξ x)) * hw'
      · simp only [B, B', Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
        rw [hbe x]
        push_cast
        congr 1
        ring
  have k2 : ∀ χ : X × X →₀ ℤ, ∃ n, N n = N' χ ∧ B n = B' χ := fun χ => by
    induction χ using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp, by simp⟩
    | add f f' h h' =>
      obtain ⟨a, a1, a2⟩ := h
      obtain ⟨b, b1, b2⟩ := h'
      exact ⟨a + b, by rw [map_add, map_add, a1, b1], by rw [map_add, map_add, a2, b2]⟩
    | single p m =>
      refine ⟨Finsupp.single (p.1 + p.2) m - Finsupp.single p.1 m - Finsupp.single p.2 m, ?_, ?_⟩
      · simp only [N, N', map_sub, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, MonomialNorms.nrm, zsmul_eq_mul]
        have e : MonomialNorms.pairE (E := E) ξ = SemisimplePairingSeparation.pairE E ξ := rfl
        rw [e, pairE_add, cca]
        ring
      · simp only [B, B', map_sub, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, zsmul_eq_mul, map_add,
          LinearMap.add_apply, hs p.2 p.1]
        push_cast
        ring
  unfold MonomialNorms.IsExponent
  simp only [hN, hB, hN', hB']
  constructor
  · rintro ⟨n, h1, h2⟩
    obtain ⟨χ, a1, a2⟩ := k1 n
    exact ⟨χ, by rw [a1, h1], by rw [a2, h2]⟩
  · rintro ⟨χ, h1, h2⟩
    obtain ⟨n, a1, a2⟩ := k2 χ
    exact ⟨n, by rw [a1, h1], by rw [a2, h2]⟩
end GlobalTheory.CuspFamilyCompare
