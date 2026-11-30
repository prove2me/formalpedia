-- Prove2me | solution 1 for GlobalTheory.ChainRule.germ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:54:08.160259+00:00
-- url     : https://prove2.me/submissions/6a5a7767-3868-4437-b876-2a94c3b90ad8

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_7c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValPullbackMonomial
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_c4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueNormalisedPullbackChainRule
import Theorems.hex_51.hex_bc.Thm_GlobalTheory_ChainRule_val_norm
import Theorems.hex_78.hex_f7.Thm_GlobalTheory_ChainRule_sval_twistPull
import Theorems.hex_00.hex_f6.Thm_GlobalTheory_ChainRule_sval_germ
import Theorems.hex_9a.hex_d7.Thm_GlobalTheory_ChainRule_frame_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8a.hex_34.Thm_Formalism_L2_Pj_Crude_OrdGe_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_e8.hex_42.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGD_exists_adRel
import Theorems.hex_d7.hex_24.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGD_wL_zero
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_9b.hex_8f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_psJet_inj
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_FrameGeo_IsExpOf_mul
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_80.hex_c2.Thm_GlobalTheory_JetSer_FBOf_ev_self
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_99.hex_cb.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_to__injective_2d1b9ff55e5a
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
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
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.ChainRule
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {y : FrPt Xo c S} (C : ChartAt Xo c y) (m : ℕ)
variable {m} {z : (jO y C.d m 1).left}
variable {J : ((jO y C.d m 1).left ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι}
variable (hJ : Good Xo.univ.t.PP.L z J)
include hJ
omit hJ
namespace GlobalTheory.ChainRule
theorem _root_.solution (β : 𝓞 E) (N k : ℕ) (hN : β * H.bar β = (N : 𝓞 E)) (w : PS S 1 C.d)
    (hw : w * ∏ i ∈ Finset.range N, ev ![C.B.A.act 1, C.B.A.act ((i : 𝓞 E) * H.w0), C.B.A.act H.w0] C.B.ph2 =
      ev ![C.B.A.act 1, C.B.A.act (H.w0 * β)] (C.B.ad β) * ev ![C.B.A.act 1, C.B.A.act 0, C.B.A.act 0] C.B.ph2)
    {F : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L k (ptO Xo y.x))}
    {F' : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (k * N : ℕ) (ptO Xo y.x))}
    (hF : IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act β) (k * N : ℕ) k F F') {f f' : PS S 1 C.d}
    (hf : IsGerm y C.d C.x C.B.A.act C.e C.wP k F f) (hf' : IsGerm y C.d C.x C.B.A.act C.e C.wP (k * N) F' f') :
    f' = ev ![C.B.A.act β] f * w ^ k := by
  obtain ⟨α₀, α, h₀, hn, hα, hT⟩ := hF
  obtain ⟨wL, hwL, hrel⟩ := ExpGD.exists_adRel C β
  refine GermFun.psJet_inj fun m => GermFun.toΓ_injective _ (fn_ext fun z _ => ?_)
  choose J hJ using fun χ : (jO y C.d m 1).left ⟶ Xo.univ.t.G.left => exists_chart Xo.univ.t.PP.isLB (χ z)
  change jv C m z f' = jv C m z _
  have p1 : ∀ a, px C m 1 ≫ Xo.univ.t.act.act a = px C m a := fun a => by
    rw [px, Category.assoc, ← Xo.univ.t.act.mul, _root_.one_mul]
  have e1 : ev ![C.B.A.act 1] f' = f' := by
    rw [C.B.A.one_act, show (![pt S C.d 0] : Fin 1 → Pt S 1 C.d) = fun j => pt S C.d j by funext j; fin_cases j; rfl,
      JetSer.FBOf.ev_self]
  have v₁ := sval_twistPull hT (lift (jBase y C.d m 1) (px C m 1)).left hJ
  rw [← Over.comp_left, comp_lift, lift_fst, lift_snd_assoc, p1, sval_germ C hJ hf, sval_germ C hJ hf', e1,
    val_corr hJ hα, val_pull hJ, ← Over.comp_left, lift_snd, _root_.mul_one] at v₁
  have h1 := ExpGD.wL_zero C β wL hrel (homAt y.x (Algebra.ofId S (Jet S (Fin 1 × Fin C.d) m))).left z J hJ
  rw [← Over.comp_left, comp_lift, MonObj.comp_one] at h1
  have v₂ := val_norm C.wP C.prim β N k hN wL hwL α₀ h₀ hn (px C m 1) hJ h1
  simp only [p1] at v₂
  have v₃ := congrArg (· ^ k) (frame_eq C hJ β N hN wL hrel w hw)
  rw [map_mul, map_pow]
  generalize (∏ i ∈ Finset.range N, cubV Xo.univ.t.cub (T := jO y C.d m 1) z J (px C m ((i : 𝓞 E) * H.w0))
        (px C m H.w0) (px C m 1)) = t at v₂ v₃
  have v₄ := congrArg Units.val v₂
  rw [← Units.mul_left_inj ((val C.wP (px C m 1).left z J * ea C z J 1 H.w0) ^ (k * N)), v₁,
    ← Units.mul_left_inj (t ^ k)]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, mul_comm k N, pow_mul] at v₃ v₄ ⊢
  linear_combination (jv C m z (ev ![C.B.A.act β] f)) * (ea C z J β (H.w0 * β)).val ^ k * v₄ +
    (jv C m z (ev ![C.B.A.act β] f)) * ((val C.wP (px C m 1).left z J).val ^ N) ^ k * v₃
end GlobalTheory.ChainRule
