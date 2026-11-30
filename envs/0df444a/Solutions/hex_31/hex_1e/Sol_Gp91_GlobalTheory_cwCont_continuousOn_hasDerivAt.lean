-- Prove2me | solution 1 for Gp91.GlobalTheory.cwCont_continuousOn_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T02:08:42.199436+00:00
-- url     : https://prove2.me/submissions/e4f6bdde-36a7-4560-be43-eaf9eec4af07

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_4f.hex_f8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_97.hex_f5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrechetContinuousContinuousOnOrbitHasDerivAt
import Theorems.hex_49.hex_84.Thm_Gp91_GlobalTheory_CWDeriv_smoothOnH_continuousOn
import Theorems.hex_ed.hex_f8.Thm_Gp91_GlobalTheory_CWDeriv_hInvol
import Theorems.hex_5c.hex_7e.Thm_Gp91_GlobalTheory_CWDeriv_sm_comb
import Theorems.hex_0c.hex_bf.Thm_Gp91_GlobalTheory_CWDeriv_dsigW_comb
import Theorems.hex_b6.hex_c6.Thm_Gp91_GlobalTheory_CWDeriv_dsigW_deriv_eq
import Theorems.hex_d2.hex_fa.Thm_Gp91_GlobalTheory_CWDeriv_dsigW_orbit
import Theorems.hex_8f.hex_f1.Thm_Gp91_GlobalTheory_CWDeriv_dsigW_orbit_smooth
import Theorems.hex_ae.hex_db.Thm_Gp91_GlobalTheory_CWDeriv_cw_tendsto
import Theorems.hex_c4.hex_cc.Thm_Gp91_GlobalTheory_CWDeriv_lin_comb
import Theorems.hex_06.hex_5e.Thm_AAInvW_ana_expt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_bb.Thm_Gp91_GlobalTheory_T_derivedAction_discreteSeries_properties
import Theorems.hex_8d.hex_c0.Thm_PI_UnitaryGroupMassFormula_CapelliEig_smooth_right_action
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory
open Filter Topology CWDeriv
namespace Gp91.GlobalTheory
theorem _root_.solution : PI.KFinSmooth → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (R : Rep k r), R.IsDG ε mu → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (Bm : R.H → V), (∀ v ∈ R.sm, ∀ w ∈ R.sm, Bm (v + w) = Bm v + Bm w) → (∀ (a : ℂ), ∀ v ∈ R.sm, Bm (a • v) = a • Bm v) → PI.BesselMapUniq.IsCWCont (k := k) (r := r) R.σ Bm → ∀ v ∈ R.sm, ContinuousOn (fun g => Bm (R.σ g v)) (GG k r) ∧ ∀ X, PI.UpqRep.InLieHpk k r X → HasDerivAt (fun t : ℝ => Bm (R.σ (NormedSpace.exp ((t : ℂ) • X)) v)) (Bm (PI.UpqRep.dsig (k := k) (r := r) R.σ X v)) 0 := by
  intro hK k r ε mu R hR V _ _ Bm ha hs hB v hv
  have hD : DerFacts R := fun X hX =>
    ⟨(GlobalTheory.T.derivedAction_discreteSeries_properties hK k r ε mu R hR X hX).1, (GlobalTheory.T.derivedAction_discreteSeries_properties hK k r ε mu R hR X hX).2.2.2.2⟩
  have hsm := PI.UnitaryGroupMassFormula.CapelliEig.smooth_right_action k r ε mu R.H R.σ hR.2 v hv
  have h0 : (0 : R.H) ∈ R.sm := R.smSub.zero_mem
  have hB0 : Bm 0 = 0 := by simpa using hs 0 0 h0
  constructor
  · intro g hg
    have h1 := cw_tendsto hB (l := 𝓝[GG k r] g) (u := fun x => (1 : ℂ) • (R.σ x v - R.σ g v) - 0)
      (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact sm_comb 1 (hsm x hx) (hsm g hg) h0)
      (by
        intro W hW
        have h2 := (smoothOnH_continuousOn (dsigW_orbit_smooth hR hD hv W hW) g hg).tendsto
        have hW0 : PI.UpqRep.dsigW (k := k) (r := r) R.σ W 0 = 0 := by
          have h := dsigW_comb hD W hW 0 h0 h0 h0
          simp only [zero_smul, zero_sub, neg_zero] at h
          rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
          simpa using h
        rw [← tendsto_sub_nhds_zero_iff] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [dsigW_comb hD W hW 1 (hsm x hx) (hsm g hg) h0, hW0, one_smul, sub_zero])
    refine tendsto_sub_nhds_zero_iff.mp (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [lin_comb ha hs 1 (hsm x hx) (hsm g hg) h0, hB0, one_smul, sub_zero]
  · intro X hX
    have hexp : ∀ t : ℝ, R.σ (NormedSpace.exp ((t : ℂ) • X)) v ∈ R.sm :=
      fun t => hsm _ (AAInvW.ana_expt (hInvol k r) hX t)
    have hd := ((hD X hX).1 v hv).1
    have h1 := cw_tendsto hB (l := 𝓝[≠] (0 : ℝ))
      (u := fun t : ℝ => (((t - 0)⁻¹ : ℝ) : ℂ) • (R.σ (NormedSpace.exp ((t : ℂ) • X)) v -
        R.σ (NormedSpace.exp (((0 : ℝ) : ℂ) • X)) v) - PI.UpqRep.dsig (k := k) (r := r) R.σ X v)
      (Eventually.of_forall fun t => sm_comb _ (hexp t) (hexp 0) hd)
      (by
        intro W hW
        have h2 := (dsigW_orbit hR hD hv W hW (dsigW_orbit_smooth hR hD hv W hW) X hX).2 1
          (by simp [PI.UpqRep.inUH])
        simp only [Matrix.mul_one] at h2
        have h3 := dsigW_deriv_eq hD W hW hexp hd ((hD X hX).1 v hv).2 h2
        rw [h3, hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff] at h2
        refine h2.congr fun t => ?_
        rw [dsigW_comb hD W hW _ (hexp t) (hexp 0) hd, Complex.coe_smul]
        rfl)
    rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
    refine h1.congr fun t => ?_
    rw [lin_comb ha hs _ (hexp t) (hexp 0) hd, Complex.coe_smul]
    rfl
end Gp91.GlobalTheory
