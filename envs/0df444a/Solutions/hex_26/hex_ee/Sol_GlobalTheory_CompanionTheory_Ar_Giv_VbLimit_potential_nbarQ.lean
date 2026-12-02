-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.VbLimit.potential_nbarQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:30:52.37449+00:00
-- url     : https://prove2.me/submissions/939bcdef-7412-4488-8f54-69e397e65d70

import Mathlib
import Definitions.hex_45.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVb
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
import Theorems.hex_6d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_holoOn_mono
import Theorems.hex_25.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_add
import Theorems.hex_12.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_const_mul
import Theorems.hex_a3.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_sub
import Theorems.hex_1b.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_ReHolAt_sum
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_reHolAt_log_sections
import Theorems.hex_aa.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_reHolAt_log_vert
import Theorems.hex_95.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_VbLimit_log_nbarQ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_51.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_add
import Theorems.hex_af.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_const_mul
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_sub
import Theorems.hex_9e.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_ReHolAt_sum
import Theorems.hex_51.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Push_DCont_reHolAt_log_sections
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
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_70.hex_09.Thm_ReciprocityTheory_AnForm_M_holoOn_mono
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
theorem _root_.solution (X : ComponentSetting D O Lt) (Θ : LocPot X.M.Xc) (hs : ∀ x, ∀ y₀ ∈ (Θ).U x ∩ Set.univ,
      ∃ U : Set X.M.Xc, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ (Θ).U x ∩ Set.univ ∧ ∃ s : X.M.Xc → (Σ k, ι k) → ℂ,
        (∀ y' ∈ U, s y' ∈ mcPts (mCoordIdeal D.y) ∧ X.M.proj (s y') = y') ∧
        (∀ p, X.M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : X.M.Xc → ℂ, X.M.atlas.HoloOn U G ∧
          ∀ y' ∈ U, (Θ).φ x y' - (fun z => Real.log (D.A'.h z)) (s y') = (G y').re)
    (hYo : IsOpen X.S.R.Yo) (B p q : ℕ) (hq : 1 ≤ q) (t : ℝ) (x : X.M.Xc) (y₀ : X.M.Xc)
    (hy : y₀ ∈ (X.S.R.th + Θ.rsmul ((p : ℝ) / q) + LocPot.ofFun (X.S.regWeight t)).U x ∩ X.S.R.Yo) :
    ∃ U : Set X.M.Xc, IsOpen U ∧ y₀ ∈ U ∧
      U ⊆ (X.S.R.th + Θ.rsmul ((p : ℝ) / q) + LocPot.ofFun (X.S.regWeight t)).U x ∩ X.S.R.Yo ∧
      ∃ s : X.M.Xc → (Σ k, ι k) → ℂ, (∀ y' ∈ U, s y' ∈ mcPts (mCoordIdeal D.y) ∧ X.M.proj (s y') = y') ∧
        (∀ p, X.M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : X.M.Xc → ℂ, X.M.atlas.HoloOn U G ∧
          ∀ y' ∈ U, (X.S.R.th + Θ.rsmul ((p : ℝ) / q) + LocPot.ofFun (X.S.regWeight t)).φ x y' -
            (fun z => (q : ℝ)⁻¹ * Real.log ((X.NbarQ B p q t).h z)) (s y') = (G y').re := by
  have hth : y₀ ∈ X.S.R.th.U x := hy.1.1.1
  have hΘy : y₀ ∈ Θ.U x := hy.1.1.2
  obtain ⟨U₁, hU₁, hy₁, hU₁s, s, hsm, hsH, G₁, hG₁, hr₁⟩ := X.S.th_ref x y₀ hth
  obtain ⟨U₂, hU₂, hy₂, hU₂s, s₂, hsm₂, hsH₂, G₂, hG₂, hr₂⟩ := hs x y₀ ⟨hΘy, Set.mem_univ _⟩
  have hsec : IsSecOn X.M U₁ s := ⟨hsm, hsH⟩
  have hsec₂ : IsSecOn X.M U₂ s₂ := ⟨hsm₂, hsH₂⟩
  have hA : ∀ z ∈ mcPts (mCoordIdeal D.y), ∀ c : K → ℂ, (∀ k, c k ≠ 0) →
      D.A'.h (torusSmul c z) = (∏ k, ‖c k‖ ^ D.a' k) * D.A'.h z := by
    intro z _ c hc
    have := D.A'.smul c z hc
    rw [D.A'_deg] at this
    exact this
  have h1 : ReHolAt X.M.atlas (fun y => (G₁ y).re) y₀ :=
    ⟨U₁, hU₁, hy₁, G₁, hG₁, fun _ _ => rfl⟩
  have h2 : ReHolAt X.M.atlas (fun y => (G₂ y).re) y₀ :=
    ⟨U₂, hU₂, hy₂, G₂, hG₂, fun _ _ => rfl⟩
  have h3 := reHolAt_log_sections hU₁ hU₂ hsec hsec₂ hA (fun z hz => D.A'.pos z hz.1) hy₁ hy₂
  have h4 : ReHolAt X.M.atlas (fun y => ∑ p' ∈ D.SB B, Real.log (D.vertFactor p' (s y))) y₀ :=
    ReHolAt.sum _ fun p' hp' => reHolAt_log_vert D (Finset.mem_filter.1 hp').1 hU₁ hsec hy₁
  have hall := (h1.add ((h2.add h3).const_mul ((p : ℝ) / q))).sub h4
  obtain ⟨W, hW, hyW, G, hG, hWG⟩ := hall
  refine ⟨W ∩ (U₁ ∩ (U₂ ∩ X.S.R.Yo)), hW.inter (hU₁.inter (hU₂.inter hYo)), ⟨hyW, hy₁, hy₂, hy.2⟩, ?_, s,
    fun y' hy' => hsm y' hy'.2.1, fun p => holoOn_mono (hsH p) fun y' hy' => hy'.2.1, G,
    holoOn_mono hG Set.inter_subset_left, fun y' hy' => ?_⟩
  · intro y' hy'
    exact ⟨⟨⟨(hU₁s hy'.2.1 : _), (hU₂s hy'.2.2.1).1⟩, Set.mem_univ _⟩, hy'.2.2.2⟩
  · have hm := hsm y' hy'.2.1
    have e1 := hr₁ y' hy'.2.1
    have e2 := hr₂ y' hy'.2.2.1
    rw [← hWG y' hy'.1]
    show X.S.R.th.φ x y' + (p : ℝ) / q * Θ.φ x y' + X.S.regWeight t y' -
      (q : ℝ)⁻¹ * Real.log ((X.NbarQ B p q t).h (s y')) = _
    rw [log_nbarQ X B p q hq t hm.1, hm.2]
    simp only at e2 ⊢
    rw [← e1, ← e2]
    ring
end GlobalTheory.CompanionTheory.Ar.Giv.VbLimit
