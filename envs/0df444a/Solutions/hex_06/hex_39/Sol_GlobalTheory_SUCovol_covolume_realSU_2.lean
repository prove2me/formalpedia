-- Prove2me | solution 2 for GlobalTheory.SUCovol.covolume_realSU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:03:01.162521+00:00
-- url     : https://prove2.me/submissions/d9aea036-6594-40e7-acba-3c478c512ebf

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ae.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfB
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_bb.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousOnRmul
import Definitions.hex_b1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarSpecialUnitaryLyingOverFlagDomainStatement
import Definitions.hex_ff.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarSpecialUnitaryEqSmulHaarStatement
import Definitions.hex_cf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeRealSpecialUnitaryEqFlagDomainMass
import Theorems.hex_08.hex_46.Thm_GlobalTheory_SUCovol_countable_GL
import Theorems.hex_6d.hex_f2.Thm_GlobalTheory_SUCovol_rmul_assoc
import Theorems.hex_71.hex_1c.Thm_GlobalTheory_SUCovol_rmul_idF
import Theorems.hex_9b.hex_a1.Thm_GlobalTheory_SUCovol_idF_mem
import Theorems.hex_8e.hex_cb.Thm_GlobalTheory_SUCovol_rmul_mem
import Theorems.hex_41.hex_6d.Thm_GlobalTheory_SUCovol_invB_mem
import Theorems.hex_a5.hex_20.Thm_GlobalTheory_SUCovol_rmul_invB
import Theorems.hex_56.hex_2b.Thm_GlobalTheory_SUCovol_lact_rmul
import Theorems.hex_10.hex_58.Thm_GlobalTheory_SUCovol_lact_mul
import Theorems.hex_45.hex_29.Thm_GlobalTheory_SUCovol_lact_one
import Theorems.hex_7e.hex_70.Thm_GlobalTheory_SUCovol_continuous_lact
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_SUCovol_measurableSet_Bor
import Theorems.hex_80.hex_51.Thm_GlobalTheory_SUCovol_frOf_smul
import Theorems.hex_12.hex_71.Thm_GlobalTheory_SUCovol_continuous_frOf
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_5b.Thm_GlobalTheory_FrameLoc_measurableSet_Bor
import Theorems.hex_92.hex_51.Thm_GlobalTheory_SUVol_embGL_mem_realSU
import Theorems.hex_06.hex_2b.Thm_GlobalTheory_T_exists_haar_specialUnitary_lying_over_flagDomain
import Theorems.hex_d5.hex_af.Thm_GlobalTheory_T_riemannianHaar_specialUnitary_eq_smul_haar
import Theorems.hex_b9.hex_5c.Thm_GlobalTheory_UnitaryInvMeasure_continuous_rmul
import Theorems.hex_d8.hex_35.Thm_GlobalTheory_strongContragredient_apply
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_83.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_assoc
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_b4.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_countable_GL
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_62.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_cpt
import Theorems.hex_de.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cpt_inj
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
attribute [local simp] GlobalTheory.strongContragredient_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SUCovol
namespace GlobalTheory.SUCovol
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x : Frame X.Ψ r) (FF : Set (ReciprocityTheory.L2DbarEstimates.V (nd X))) [MeasurableSpace (realSU X.Ψ X.Gm)] [BorelSpace (realSU X.Ψ X.Gm)], 1 ≤ r → (∀ γ ∈ X.Γ, (γ : Matrix (Fin r) (Fin r) E).det = 1) → IsOrth X x → IsFundSet X x FF → ENNReal.ofReal (((2 : ℝ) ^ (r * (r - 1) / 2) * (2 * Real.pi) ^ (r - 1) * Real.sqrt r) ^ fdeg E) * muF X x FF = covolume (inReal X.Ψ X.Gm X.Γ) (realSU X.Ψ X.Gm) (riemHaar X.Ψ X.Gm x) := by
  intro E _ _ _ r X x FF _ _ hr hdet hx hFF
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0∞, C = ENNReal.ofReal (((2 : ℝ) ^ (r * (r - 1) / 2) * (2 * Real.pi) ^ (r - 1) *
      Real.sqrt r) ^ fdeg E) := ⟨_, rfl⟩
  rw [← hC]
  obtain ⟨ν, hν, hνφ⟩ := GlobalTheory.T.exists_haar_specialUnitary_lying_over_flagDomain E r X x hr hx
  have hμ : riemHaar X.Ψ X.Gm x = C • ν := by rw [hC]; exact GlobalTheory.T.riemannianHaar_specialUnitary_eq_smul_haar E r X x ν hr hx hν hνφ
  have KF : ∀ φ : Frame X.Ψ r → ℝ≥0∞, Measurable φ → (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul y b) = φ y) →
      ∫⁻ g, φ (frOf X x g) ∂riemHaar X.Ψ X.Gm x = C * ∫⁻ z, φ (cpt X x z) ∂muF X x := by
    intro φ hφ hB
    rw [hμ, lintegral_smul_measure, smul_eq_mul]
    exact congrArg (C * ·) (hνφ φ hφ hB)
  obtain ⟨hFFm, hFFO, hFFinj, hFFae⟩ := hFF
  haveI := countable_GL (E := E) (r := r)

  obtain ⟨T, hTdef⟩ : ∃ T : Set (Frame X.Ψ r), T = (fun p : ReciprocityTheory.L2DbarEstimates.V (nd X) × Frame X.Ψ r =>
      rmul (cpt X x p.1) p.2) '' (FF ×ˢ Bor X.Ψ r) := ⟨_, rfl⟩
  have memT : ∀ y, y ∈ T ↔ ∃ z ∈ FF, ∃ b ∈ Bor X.Ψ r, y = rmul (cpt X x z) b := by
    intro y; rw [hTdef]; constructor
    · rintro ⟨⟨z, b⟩, ⟨hz, hb⟩, rfl⟩; exact ⟨z, hz, b, hb, rfl⟩
    · rintro ⟨z, hz, b, hb, rfl⟩; exact ⟨(z, b), ⟨hz, hb⟩, rfl⟩
  have hTm : MeasurableSet T := by
    rw [hTdef]
    haveI : PolishSpace (Frame X.Ψ r) := {}
    haveI : PolishSpace (ReciprocityTheory.L2DbarEstimates.V (nd X) × Frame X.Ψ r) := {}
    refine (hFFm.prod (measurableSet_Bor X.Ψ r)).image_of_continuousOn_injOn ?_ ?_
    · exact ((GlobalTheory.UnitaryInvMeasure.continuous_rmul X).comp
        (((KU.cont_cpt X x).comp continuous_fst).prodMk continuous_snd)).continuousOn
    · intro p hp q hq h
      obtain ⟨h1, h2⟩ := KU.cpt_inj X hx hp.2 hq.2 h
      exact Prod.ext h1 h2
  have hTB : ∀ y, ∀ b ∈ Bor X.Ψ r, rmul y b ∈ T ↔ y ∈ T := by
    intro y b hb
    constructor
    · intro h
      obtain ⟨z, hz, b', hb', e⟩ := (memT _).1 h
      refine (memT _).2 ⟨z, hz, rmul b' (invB b), rmul_mem hb' (invB_mem hb), ?_⟩
      rw [← rmul_assoc, ← e, rmul_assoc, rmul_invB hb, rmul_idF]
    · intro h
      obtain ⟨z, hz, b', hb', e⟩ := (memT _).1 h
      exact (memT _).2 ⟨z, hz, rmul b' b, rmul_mem hb' hb, by rw [e, rmul_assoc]⟩
  have hcptT : ∀ z, cpt X x z ∈ T ↔ z ∈ FF := by
    intro z; constructor
    · intro h
      obtain ⟨z', hz', b, hb, e⟩ := (memT _).1 h
      have e' : rmul (cpt X x z) (idF X.Ψ r) = rmul (cpt X x z') b := by rw [rmul_idF]; exact e
      rw [(KU.cpt_inj X hx (idF_mem X.Ψ r) hb e').1]; exact hz'
    · intro hz; exact (memT _).2 ⟨z, hz, idF X.Ψ r, idF_mem X.Ψ r, (rmul_idF _).symm⟩

  obtain ⟨S, hSdef⟩ : ∃ S : Set (Frame X.Ψ r), S = ⋃ γ : X.Γ, (lact ((γ : GL (Fin r) E)⁻¹)) ⁻¹' T :=
    ⟨_, rfl⟩
  have memS : ∀ y, y ∈ S ↔ ∃ γ ∈ X.Γ, lact γ⁻¹ y ∈ T := by
    intro y; rw [hSdef, Set.mem_iUnion]
    exact ⟨fun ⟨γ, h⟩ => ⟨γ, γ.2, h⟩, fun ⟨γ, hγ, h⟩ => ⟨⟨γ, hγ⟩, h⟩⟩
  have hSm : MeasurableSet S := by
    rw [hSdef]; exact MeasurableSet.iUnion fun γ => (continuous_lact _).measurable hTm
  have hSB : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, rmul y b ∈ S ↔ y ∈ S := by
    intro y _ b hb
    rw [memS, memS]
    simp only [lact_rmul]
    exact exists_congr fun γ => and_congr_right fun _ => hTB _ b hb
  have hfm : Measurable (frOf X x) := (continuous_frOf X x).measurable
  have hind : ∀ (A : Set (Frame X.Ψ r)) (y y' : Frame X.Ψ r), (y ∈ A ↔ y' ∈ A) →
      A.indicator (1 : Frame X.Ψ r → ℝ≥0∞) y = A.indicator 1 y' := by
    intro A y y' h
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h.1 hy)]; rfl
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt h.2 hy)]
  have hpre : ∀ A : Set (Frame X.Ψ r), (fun g => A.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (frOf X x g)) =
      (frOf X x ⁻¹' A).indicator 1 := by
    intro A; funext g
    by_cases hg : frOf X x g ∈ A
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (show g ∈ frOf X x ⁻¹' A from hg)]; rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (show g ∉ frOf X x ⁻¹' A from hg)]

  have hnull : riemHaar X.Ψ X.Gm x (frOf X x ⁻¹' Sᶜ) = 0 := by
    have hφm : Measurable (Sᶜ.indicator (1 : Frame X.Ψ r → ℝ≥0∞)) := measurable_one.indicator hSm.compl
    have hφB : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r,
        Sᶜ.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (rmul y b) = Sᶜ.indicator 1 y := by
      intro y hy b hb; exact hind _ _ _ (by rw [Set.mem_compl_iff, Set.mem_compl_iff, hSB y hy b hb])
    have h := KF _ hφm hφB
    have hzero : ∫⁻ z, Sᶜ.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (cpt X x z) ∂muF X x = 0 := by
      rw [← lintegral_zero (μ := muF X x)]
      refine lintegral_congr_ae ?_
      filter_upwards [hFFae] with z hz
      obtain ⟨z', hz', γ, hγ, b, hb, e⟩ := hz
      have hS : cpt X x z ∈ S := (memS _).2 ⟨γ, hγ, by
        rw [e, ← lact_mul, inv_mul_cancel, lact_one]; exact (memT _).2 ⟨z', hz', b, hb, rfl⟩⟩
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hS) _
    rw [hzero, mul_zero] at h
    rw [hpre, lintegral_indicator_one (hfm hSm.compl)] at h
    exact h

  have hcov : ∀ᵐ g ∂riemHaar X.Ψ X.Gm x, ∃ γ' : inReal X.Ψ X.Gm X.Γ, γ' • g ∈ frOf X x ⁻¹' T := by
    have hae : ∀ᵐ g ∂riemHaar X.Ψ X.Gm x, frOf X x g ∈ S := by
      rw [ae_iff]; exact hnull
    filter_upwards [hae] with g hg
    obtain ⟨γ, hγ, hγT⟩ := (memS _).1 hg
    have hδ : γ⁻¹ ∈ X.Γ := X.Γ.inv_mem hγ
    have hmem : embGL X.Ψ r γ⁻¹ ∈ realSU X.Ψ X.Gm :=
      embGL_mem_realSU X.Ψ X.Gm γ⁻¹ (hdet _ hδ) (X.Γ_stab _ hδ).1
    refine ⟨⟨⟨embGL X.Ψ r γ⁻¹, hmem⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨γ⁻¹, hδ, rfl⟩)⟩, ?_⟩
    rw [Set.mem_preimage, Subgroup.smul_def, smul_eq_mul, frOf_smul X x _ g γ⁻¹ rfl]
    exact hγT
  have hdisj : Pairwise (Function.onFun (AEDisjoint (riemHaar X.Ψ X.Gm x))
      fun γ' : inReal X.Ψ X.Gm X.Γ => γ' • (frOf X x ⁻¹' T)) := by
    intro γ1 γ2 hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    intro g hg1 hg2
    obtain ⟨h1, hh1, rfl⟩ := Set.mem_smul_set.1 hg1
    obtain ⟨h2, hh2, he⟩ := Set.mem_smul_set.1 hg2
    apply hne
    obtain ⟨c1, hc1, e1⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 γ1.2)
    obtain ⟨c2, hc2, e2⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 γ2.2)
    obtain ⟨z1, hz1, b1, hb1, hf1⟩ := (memT _).1 hh1
    obtain ⟨z2, hz2, b2, hb2, hf2⟩ := (memT _).1 hh2
    have hfr : lact c2 (frOf X x h2) = lact c1 (frOf X x h1) := by
      have := congrArg (frOf X x) he
      rwa [Subgroup.smul_def, Subgroup.smul_def, smul_eq_mul, smul_eq_mul,
        frOf_smul X x _ h2 c2 e2, frOf_smul X x _ h1 c1 e1] at this
    have hc : c2⁻¹ * c1 ∈ X.Γ := X.Γ.mul_mem (X.Γ.inv_mem hc2) hc1
    have h21 : rmul (cpt X x z2) b2 = lact (c2⁻¹ * c1) (rmul (cpt X x z1) b1) := by
      rw [← hf2, ← hf1, lact_mul, ← hfr, ← lact_mul, inv_mul_cancel, lact_one]
    have hz : z1 = z2 := by
      refine hFFinj z1 hz1 z2 hz2 _ hc (rmul b1 (invB b2)) (rmul_mem hb1 (invB_mem hb2)) ?_
      rw [← rmul_assoc, lact_rmul, ← h21, rmul_assoc, rmul_invB hb2, rmul_idF]
    subst hz
    have hfree : lact (c2⁻¹ * c1) (cpt X x z1) = rmul (cpt X x z1) (rmul b2 (invB b1)) := by
      rw [← rmul_assoc, h21, lact_rmul, rmul_assoc, rmul_invB hb1, rmul_idF]
    have h1' := X.Γ_free _ hc (cpt X x z1) (hFFO hz1) _ (rmul_mem hb2 (invB_mem hb1)) hfree
    have hcc : c1 = c2 := (inv_mul_eq_one.1 h1').symm
    subst hcc
    exact Subtype.ext (Subtype.ext (e1.symm.trans e2))

  have hDμ : riemHaar X.Ψ X.Gm x (frOf X x ⁻¹' T) = C * muF X x FF := by
    have hφm : Measurable (T.indicator (1 : Frame X.Ψ r → ℝ≥0∞)) := measurable_one.indicator hTm
    have hφB : ∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r,
        T.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (rmul y b) = T.indicator 1 y := by
      intro y _ b hb; exact hind _ _ _ (hTB y b hb)
    have h := KF _ hφm hφB
    have e2 : (fun z => T.indicator (1 : Frame X.Ψ r → ℝ≥0∞) (cpt X x z)) = FF.indicator 1 := by
      funext z
      by_cases hz : z ∈ FF
      · rw [Set.indicator_of_mem ((hcptT z).2 hz), Set.indicator_of_mem hz]; rfl
      · rw [Set.indicator_of_notMem (mt (hcptT z).1 hz), Set.indicator_of_notMem hz]
    rw [hpre, e2, lintegral_indicator_one (hfm hTm), lintegral_indicator_one hFFm] at h
    exact h
  have hfd : IsFundamentalDomain (inReal X.Ψ X.Gm X.Γ) (frOf X x ⁻¹' T) (riemHaar X.Ψ X.Gm x) :=
    ⟨(hfm hTm).nullMeasurableSet, hcov, hdisj⟩
  haveI : Countable (inReal X.Ψ X.Gm X.Γ) := by
    let f : {γ : X.Γ // embGL X.Ψ r (γ : GL (Fin r) E) ∈ realSU X.Ψ X.Gm} → inReal X.Ψ X.Gm X.Γ :=
      fun p => ⟨⟨embGL X.Ψ r p.1, p.2⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨p.1, p.1.2, rfl⟩)⟩
    refine Function.Surjective.countable (f := f) ?_
    rintro ⟨⟨g, hg⟩, hgm⟩
    obtain ⟨c, hc, e⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hgm)
    exact ⟨⟨⟨c, hc⟩, e ▸ hg⟩, Subtype.ext (Subtype.ext e)⟩
  haveI : MeasurableConstSMul (inReal X.Ψ X.Gm X.Γ) (realSU X.Ψ X.Gm) :=
    ⟨fun c => by
      show Measurable fun a : realSU X.Ψ X.Gm => (c : realSU X.Ψ X.Gm) * a
      exact (continuous_mul_left _).measurable⟩
  haveI : (riemHaar X.Ψ X.Gm x).IsMulLeftInvariant := by rw [hμ]; infer_instance
  haveI : SMulInvariantMeasure (inReal X.Ψ X.Gm X.Γ) (realSU X.Ψ X.Gm) (riemHaar X.Ψ X.Gm x) :=
    ⟨fun c s _ => measure_preimage_mul (riemHaar X.Ψ X.Gm x) (c : realSU X.Ψ X.Gm) s⟩
  rw [hfd.covolume_eq_volume, hDμ]
end GlobalTheory.SUCovol
