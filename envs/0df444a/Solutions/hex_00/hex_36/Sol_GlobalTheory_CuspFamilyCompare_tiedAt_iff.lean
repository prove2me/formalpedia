-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.tiedAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:37:42.556481+00:00
-- url     : https://prove2.me/submissions/4173b94a-f747-4615-8d97-1618d098d129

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
import Theorems.hex_94.hex_de.Thm_GlobalTheory_CuspFamilyCompare_isMotiveOf_reindex
import Theorems.hex_a7.hex_8d.Thm_GlobalTheory_CuspFamilyCompare_isMotiveOf_remark
import Theorems.hex_0b.hex_cb.Thm_GlobalTheory_CuspFamilyCompare_markingAt_of_marking
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_CuspFamilyCompare_marking_of_markingAt
import Theorems.hex_48.hex_58.Thm_GlobalTheory_CuspFamilyCompare_torsionParam_transfer
import Theorems.hex_60.hex_5f.Thm_GlobalTheory_CuspFamilyCompare_emb_ssNu
import Theorems.hex_27.hex_d1.Thm_GlobalTheory_CuspFamilyCompare_EFf_swap
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_CuspFamilyCompare_perFr_add
import Theorems.hex_85.hex_e2.Thm_GlobalTheory_CuspFamilyCompare_blocks_eq
import Theorems.hex_b3.hex_9d.Thm_GlobalTheory_CuspFamilyCompare_eTwoPi_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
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
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
variable {D : D7} {T : Core D} {j : ℕ}
variable {σ : T.Q.c.F →+* ℂ} {k : (T.U j σ).Comp} {x : ((T.U j σ).X k).dom} {ξ : Fin D.R.r → D.host.E}
  {ν : ((T.U j σ).X k).Ψ → ℝ} {lam : Fin (D.R.r - 2) → Fin D.R.r → D.host.E}
set_option maxHeartbeats 1600000
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution (hU : IsUnf (T.U j σ)) {o : MonomialNorms.CMObj T j} {d : ArcDatumAt T j o.fld}
    (ψ : letI := T.Q.H.starRing; d.a.D₀.P.A.left ⟶ o.xB.P.A.left) (ξ₁ : Module.Dual ℤ d.a.D₀.X)
    (χ₀ : d.a.D₀.X × d.a.D₀.X →₀ ℤ) (σ₁ : o.fld →+* ℂ)
    (hΨ : letI := T.Q.H.starRing; IsGrpPullback o.xΨ.P.A o.AΨ.A (gmap o.K₁) o.φΨg)
    (h' : letI := T.Q.H.starRing; IsGrpPullback o.x'.P.A o.A'.A (gmap o.K₁) o.φ'g) :
    letI := T.Q.H.starRing
    MonomialNorms.TiedAt o d ξ₁ (SemisimplePairingSeparation.ssNu D.host.E T.Q.l.M ξ₁ χ₀) (ψ ≫ o.φB) σ₁ k x ξ ν lam ↔
      SemisimplePairingSeparation.TiedAt D.host.AA (T.U j σ) k x ξ ν lam o d.a ψ ξ₁ χ₀ σ₁ := by
  letI := T.Q.H.starRing
  letI := SemisimplePairingSeparation.fracAlg σ₁
  have hp : ((T.U j σ).X k).p0 = (T.Q.Dw j).q := (hU.2.1 k).1
  obtain ⟨tΨ1, tΨ2⟩ := torsionParam_transfer D.host.E o.K₁ σ₁ D.host.AA o.AΨ o.oaΨ o.xΨ o.φΨg hΨ
  obtain ⟨t'1, t'2⟩ := torsionParam_transfer D.host.E o.K₁ σ₁ D.host.AA o.A' o.oa' o.x' o.φ'g h'
  constructor
  · rintro ⟨hσ, g, e, s₀, P₀, y, ex, t, rfl, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hm, m12, m13, hξ, hν,
      ε, κΨ, κ', e1, e2, kΨ, k', lΨ, l'⟩
    have mot : SemisimplePairingSeparation.IsMotiveOf d.a σ₁ ((T.U j σ).X k) ξ (fun m => relab T.Q.c σ (e m).1)
        (MonomialNorms.perVec (σ := σ) ((T.U j σ).X k) e (((T.U j σ).X k).flow ξ s₀ x.1)) t y ex := by
      refine ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, ?_, fun n v v' z hn hv hv' hz =>
        m11 n v v' z hn hv hv' (hz.trans (eTwoPi_eq _ _).symm), m12, m13⟩
      rintro ⟨v, hv⟩ ⟨b, rfl⟩ s
      exact m10 b hv s
    obtain ⟨g', e', t', hm', c1, c2⟩ := markingAt_of_marking D T j σ k x g e t hU hm
    have mot' := isMotiveOf_remark _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mot
      (fun v w => funext fun i => perFr_add _ _ _ _ _ _) t' c1 c2
    have mot'' := isMotiveOf_reindex _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mot' g' (e'.trans e.symm)
    obtain ⟨paΨ, pΨ, qΨ⟩ := tΨ1 κΨ kΨ
    obtain ⟨pa', p', q'⟩ := t'1 κ' k'
    have ety : (fun m => relab T.Q.c σ (e ((e'.trans e.symm) m)).1) = fun m => relab T.Q.c σ (e' m).1 :=
      funext fun m => by rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    refine ⟨hσ, g', e', t', s₀, _, y, _, paΨ, pa', hm', fun v m => ?_, ety ▸ mot'', fun v => ?_, fun τ => ?_, pΨ, p',
      blocks_eq ε e1 e2, fun i m hi => ?_, fun i m hi => ?_⟩
    · show perFr _ _ v (relab T.Q.c σ (e (e.symm (e' m))).1) (e (e.symm (e' m))).2 = _
      rw [Equiv.apply_symm_apply]
    · rw [hξ v, EFf_swap, neg_neg]
    · exact Complex.ofReal_injective ((hν τ).trans (emb_ssNu χ₀ τ.1).symm)
    · obtain rfl : m = ε (.inl i) := Fin.ext (hi.trans (e1 i).symm)
      refine ⟨(l' i).1, fun b => ?_⟩
      simp only [Equiv.apply_symm_apply]
      rw [Over.comp_left, q', Category.assoc]
      exact (l' i).2 b
    · obtain rfl : m = ε (.inr i) := Fin.ext (by rw [hi, e2, hp])
      refine ⟨(lΨ i).1, fun b => ?_⟩
      simp only [Equiv.apply_symm_apply]
      rw [Over.comp_left, qΨ, Category.assoc]
      exact (lΨ i).2 b
  · rintro ⟨hσ, g, e, t, s₀, P₀, y, ex, paΨ, pa', hm, hP, mot, hξ, hν, pΨ, p', hr, l', lΨ⟩
    obtain ⟨t', ht, hm'⟩ := marking_of_markingAt D T j σ k x g e t hm
    obtain rfl : t = t' := funext fun v => (ht v).symm
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13⟩ := mot
    obtain ⟨κΨ, kΨ, qΨ⟩ := tΨ2 paΨ pΨ
    obtain ⟨κ', k', q'⟩ := t'2 pa' p'
    let ε : Fin ((T.Q.Dw j).q - 1) ⊕ Fin ((T.Q.Dw j).p - 1) ≃ Fin (D.R.r - 2) :=
      finSumFinEquiv.trans (finCongr hr.symm)
    have e1 : ∀ i, (ε (.inl i) : ℕ) = i := fun i => rfl
    have e2 : ∀ i, (ε (.inr i) : ℕ) = (T.Q.Dw j).q - 1 + i := fun i => rfl
    refine ⟨hσ, g, e, s₀, P₀, y, ex, t', funext fun v => funext fun m => hP v m, m1, m2, m3, m4, m5, m6, m7, m8, m9,
      fun a ha w => m10 ⟨_, ha⟩ ⟨a, rfl⟩ w,
      fun n v v' z hn hv hv' hz => m11 n v v' z hn hv hv' (hz.trans (eTwoPi_eq _ _)), hm', m12, m13,
      fun v => ?_, fun τ => ?_, ε, κΨ, κ', e1, fun i => by rw [e2, hp], kΨ, k', fun i => ⟨(lΨ i _ (e2 i)).1, fun b => ?_⟩,
      fun i => ⟨(l' i _ (e1 i)).1, fun b => ?_⟩⟩
    · rw [hξ v, EFf_swap]
    · rw [hν τ]; exact emb_ssNu χ₀ τ.1
    · rw [← (lΨ i _ (e2 i)).2 b, Over.comp_left, qΨ, Category.assoc]
    · rw [← (l' i _ (e1 i)).2 b, Over.comp_left, q', Category.assoc]
end GlobalTheory.CuspFamilyCompare
