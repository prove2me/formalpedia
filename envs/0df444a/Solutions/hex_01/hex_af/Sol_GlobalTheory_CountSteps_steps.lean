-- Prove2me | solution 1 for GlobalTheory.CountSteps.steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:15:37.146916+00:00
-- url     : https://prove2.me/submissions/67fcd942-23a2-4b15-97fe-354f10bccedb

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_38.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualPropertiesStatement
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorantsStatement
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Theorems.hex_6b.hex_d3.Thm_GlobalTheory_CountSteps_strict_eq
import Theorems.hex_35.hex_04.Thm_GlobalTheory_CountSteps_isSat_of_le
import Theorems.hex_07.hex_13.Thm_GlobalTheory_CountSteps_quot_slope_lt
import Theorems.hex_60.hex_2a.Thm_GlobalTheory_CountSteps_step_eq_bot
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_CountSteps_exp_le_iff
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_CountSteps_exp_lt_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e3.hex_45.Thm_Formalism_HN_hnStep_spec
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_54.hex_87.Thm_GlobalTheory_T_autPointLatticeIntersection_selfDual_properties
import Theorems.hex_a8.hex_12.Thm_GlobalTheory_T_autPointMajorantFrames_give_majorants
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory GlobalTheory.CountSteps
namespace GlobalTheory.CountSteps
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA) (t : ℝ), 0 < t → IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) (stepLe I x t) ∧ IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) (stepLt I x t) ∧ stepLt I x t ≤ stepLe I x t ∧ (∀ t', t < t' → stepLe I x t ≤ stepLt I x t') ∧ (stepLe I x t ≠ ⊥ → largestSize (bas I) (frm I x) (stepLe I x t) ≤ t) ∧ (stepLt I x t ≠ ⊥ → largestSize (bas I) (frm I x) (stepLt I x t) < t) ∧ (∀ N, stepLe I x t < N → N ≤ lamX I x → t < sizeQ (bas I) (frm I x) N (stepLe I x t)) ∧ (∀ N, stepLt I x t < N → N ≤ lamX I x → t ≤ sizeQ (bas I) (frm I x) N (stepLt I x t)) ∧ (1 ≤ I.n → 0 < least I x ∧ (stepLe I x t = ⊥ ↔ t < least I x) ∧ (stepLt I x t = ⊥ ↔ t ≤ least I x)) := by
  intro I x t ht
  obtain ⟨-, hfg, hspan, -, -⟩ := GlobalTheory.T.autPointLatticeIntersection_selfDual_properties I x
  obtain ⟨hTC, -, -, -, hw⟩ := GlobalTheory.T.autPointMajorantFrames_give_majorants I x
  have := hTC
  have hdet : ∀ w, IsUnit (frm I x w).det := fun w => (hw w).1
  set ρ := Formalism.HermitianLatticesTheory.realize (bas I) (frm I x) with hρ
  set L := lamX I x with hLdef
  have hLlat : IsLat ρ L := (plLat _ _ _ (bas I) (frm I x) hdet L hfg).1
  have : IsNoetherian (𝓞 I.E) L := isNoetherian_of_fg_of_noetherian L hfg
  have hNfg : ∀ N, N ≤ L → N.FG := fun N hN => Submodule.FG.of_le_of_isNoetherian hN
  set c : ℝ := Real.log 2 / 2 - logDisc I.E / (2 * (Module.finrank ℚ I.E : ℝ)) with hc

  have hlarge : ∀ N, N ≤ L → N ≠ ⊥ →
      largestSize (bas I) (frm I x) N = Real.exp (c - muMin ρ N) := fun N hN h0 =>
    (sizeMu _ _ _ (bas I) (frm I x) hdet N (hNfg N hN) h0).2.2.2.2.1
  have hsq : ∀ N S, N ≤ L → N ≠ ⊥ → IsSat ρ N S → S ≠ N →
      sizeQ (bas I) (frm I x) N S = Real.exp (c - Formalism.F.slope (Formalism.F.quot (zl ρ N) (zl ρ S))) :=
    fun N S hN h0 hS hne => (sizeMu _ _ _ (bas I) (frm I x) hdet N (hNfg N hN) h0).2.2.1 S hS hne
  set θ := c - Real.log t with hθ

  have hLe : stepLe I x t = hnStep ρ L θ := by
    unfold stepLe hnStep
    refine congrArg sSup (Set.ext fun N => ?_)
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hN, h0, hs⟩
      rw [hlarge N hN h0] at hs
      exact ⟨hN, h0, (exp_le_iff ht).1 hs⟩
    · rintro ⟨hN, h0, hs⟩
      refine ⟨hN, h0, ?_⟩
      rw [hlarge N hN h0]
      exact (exp_le_iff ht).2 hs
  have hLt : stepLt I x t = sSup {N : Submodule (𝓞 I.E) (Fin I.n → I.E) |
      N ≤ L ∧ N ≠ ⊥ ∧ θ < muMin ρ N} := by
    unfold stepLt
    refine congrArg sSup (Set.ext fun N => ?_)
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hN, h0, hs⟩
      rw [hlarge N hN h0] at hs
      exact ⟨hN, h0, (exp_lt_iff ht).1 hs⟩
    · rintro ⟨hN, h0, hs⟩
      refine ⟨hN, h0, ?_⟩
      rw [hlarge N hN h0]
      exact (exp_lt_iff ht).2 hs
  obtain ⟨θ₀, hθ₀, hstrict⟩ := strict_eq hLlat θ
  have hLt' : stepLt I x t = hnStep ρ L θ₀ := hLt.trans (hstrict θ₀ hθ₀ le_rfl)
  have hsame : ∀ θ', θ < θ' → θ' ≤ θ₀ → hnStep ρ L θ' = hnStep ρ L θ₀ := fun θ' h1 h2 =>
    (hstrict θ' h1 h2).symm.trans (hstrict θ₀ hθ₀ le_rfl)
  have hspec := hnStep_spec _ _ _ ρ L hLlat θ
  have hspec₀ := hnStep_spec _ _ _ ρ L hLlat θ₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLe]; exact hspec.1
  · rw [hLt']; exact hspec₀.1
  · unfold stepLt stepLe
    exact sSup_le_sSup fun N hN => ⟨hN.1, hN.2.1, hN.2.2.le⟩
  · intro t' htt'
    unfold stepLe stepLt
    exact sSup_le_sSup fun N hN => ⟨hN.1, hN.2.1, hN.2.2.trans_lt htt'⟩
  · intro h0
    rw [hLe] at h0 ⊢
    rw [hlarge _ hspec.1.1 h0]
    exact (exp_le_iff ht).2 (hspec.2.1 h0)
  · intro h0
    rw [hLt'] at h0 ⊢
    rw [hlarge _ hspec₀.1.1 h0]
    exact (exp_lt_iff ht).2 (lt_of_lt_of_le hθ₀ (hspec₀.2.1 h0))
  · intro N h1 h2
    rw [hLe] at h1 ⊢
    rw [hsq N _ h2 (ne_bot_of_gt h1) (isSat_of_le hspec.1 h1.le h2) h1.ne]
    have hs := quot_slope_lt hLlat θ h1 h2
    exact (Real.log_lt_iff_lt_exp ht).1 (by linarith)
  · intro N h1 h2
    rw [hLt'] at h1 ⊢
    rw [hsq N _ h2 (ne_bot_of_gt h1) (isSat_of_le hspec₀.1 h1.le h2) h1.ne]

    have key : ∀ θ', θ < θ' → θ' ≤ θ₀ →
        Formalism.F.slope (Formalism.F.quot (zl ρ N) (zl ρ (hnStep ρ L θ₀))) < θ' := fun θ' h1' h2' => by
      have e := hsame θ' h1' h2'
      have := quot_slope_lt hLlat θ' (by rw [e]; exact h1) h2
      rwa [e] at this
    generalize Formalism.F.slope (Formalism.F.quot (zl ρ N) (zl ρ (hnStep ρ L θ₀))) = s at key ⊢
    have hs : s ≤ θ := by
      by_contra hcon
      push Not at hcon
      have := key (min s θ₀) (lt_min hcon hθ₀) (min_le_right _ _)
      exact lt_irrefl _ (this.trans_le (min_le_left _ _))
    exact (Real.log_le_iff_le_exp ht).1 (by linarith)
  · intro hn
    have hL0 : L ≠ ⊥ := by
      intro h
      have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
      have htop : (⊤ : Submodule I.E (Fin I.n → I.E)) = ⊥ := by
        rw [← hspan, h]
        simp
      exact top_ne_bot htop
    have hleast : least I x = Real.exp (c - muMax ρ L) := by
      unfold least
      exact (sizeMu _ _ _ (bas I) (frm I x) hdet L hfg hL0).2.2.2.1
    refine ⟨by rw [hleast]; exact Real.exp_pos _, ?_, ?_⟩
    · rw [hLe, step_eq_bot hLlat hL0, hleast, ← Real.log_lt_iff_lt_exp ht]
      constructor <;> intro h <;> linarith
    · rw [hLt', hleast, ← Real.log_le_iff_le_exp ht]
      constructor
      · intro hb
        by_contra hcon
        push Not at hcon
        have h1 : θ < muMax ρ L := by linarith
        have hm : muMax ρ L < θ₀ := (step_eq_bot hLlat hL0 θ₀).1 hb
        have := (step_eq_bot hLlat hL0 _).1 ((hsame _ h1 hm.le).trans hb)
        exact lt_irrefl _ this
      · intro h
        exact (step_eq_bot hLlat hL0 θ₀).2 (by linarith)
end GlobalTheory.CountSteps
