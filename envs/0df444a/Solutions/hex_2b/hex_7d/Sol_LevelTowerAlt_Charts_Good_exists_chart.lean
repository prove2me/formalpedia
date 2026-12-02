-- Prove2me | solution 1 for LevelTowerAlt.Charts.Good.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:30:18.823561+00:00
-- url     : https://prove2.me/submissions/cd3edcbc-f5ee-4264-9e93-e14ff2e0fcad

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_eb.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PParametricCircleIntegralAnalytic
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
import Theorems.hex_a3.hex_20.Thm_LevelTowerAlt_Charts_an_of_diff
import Theorems.hex_b4.hex_2a.Thm_LevelTowerAlt_Charts_continuousAt_of_holo
import Theorems.hex_ad.hex_dd.Thm_LevelTowerAlt_Charts_Good_locInv
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_d3.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_projHoloLocal
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open LevelTowerAlt LevelTowerAlt.Charts
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W} (M : XModel D) {γ : (Fin D.n → ℂ) → (Σ k, J k) → ℂ}
namespace LevelTowerAlt.Charts
namespace Good
theorem _root_.solution (h : Good (mCoordIdeal D.y) γ) :
    ∃ e : OpenPartialHomeomorph M.Xc (Fin D.n → ℂ), e.target = ball 0 1 ∧ (∀ t, e.symm t = M.proj (γ t)) ∧
      IsCompatChart M.atlas e := by
  let g : (Fin D.n → ℂ) → M.Xc := fun t => M.proj (γ t)
  have hinj : InjOn g (ball 0 1) := fun t ht t' ht' e => by
    obtain ⟨c, hc, e'⟩ := (M.fibre _ (h.mem _ ht') _ (h.mem _ ht)).1 e.symm
    exact h.inj t ht t' ht' c hc e'
  have hloc : ∀ x ∈ g '' ball 0 1, ∃ U : Set M.Xc, IsOpen U ∧ x ∈ U ∧ U ⊆ g '' ball 0 1 ∧
      ∀ j, AnalyticOnNhd ℂ (Function.invFunOn g (ball 0 1) ∘ (M.atlas.chart j).symm)
        ((M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' U) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨U, hU, hx, ψ, hψ, hi⟩ := h.locInv M ht
    refine ⟨U, hU, hx, fun x hx => ⟨ψ x, hi x hx⟩, fun j => ?_⟩
    refine (hψ j).congr ((M.atlas.chart j).isOpen_inter_preimage_symm hU) fun y hy => ?_
    have h1 := hi _ hy.2
    have h2 := hinj.leftInvOn_invFunOn h1.1
    simp only [g, h1.2] at h2
    exact h2.symm
  have hall : ∀ j, AnalyticOnNhd ℂ (Function.invFunOn g (ball 0 1) ∘ (M.atlas.chart j).symm)
      ((M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' (g '' ball 0 1)) := fun j y hy => by
    obtain ⟨U, -, hx, -, ha⟩ := hloc _ hy.2
    exact ha j y ⟨hy.1, hx⟩
  refine ⟨{ toPartialEquiv := (hinj.toPartialEquiv g (ball 0 1)).symm
            open_source := ?_
            open_target := isOpen_ball
            continuousOn_toFun := fun x hx => (continuousAt_of_holo hall hx).continuousWithinAt
            continuousOn_invFun := M.cont.comp h.an.continuousOn h.mem }, rfl, fun _ => rfl,
    fun j => ⟨hall j, fun t ht => ?_⟩⟩
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨U, hU, hxU, hsub, -⟩ := hloc x hx
    exact mem_of_superset (hU.mem_nhds hxU) hsub
  · have ht1 : t ∈ ball (0 : Fin D.n → ℂ) 1 := ht.1
    obtain ⟨V, hV, hz, F, hF, hFe⟩ := GlobalTheory.CompanionTheory.Ar.Giv.projHoloLocal II Ψ K J Ω W D M (M.atlas.chart j)
      (fun k => ⟨M.atlas.holo k j, M.atlas.holo j k⟩) (γ t) (h.mem t ht1) ht.2
    refine (((an_of_diff hV hF) _ hz).comp (h.an t ht1)).congr ?_
    filter_upwards [isOpen_ball.mem_nhds ht1, (h.an t ht1).continuousAt.preimage_mem_nhds (hV.mem_nhds hz)]
      with t' h1 h2
    exact ((hFe _ ⟨h2, h.mem t' h1⟩).2).symm
end Good
end LevelTowerAlt.Charts
