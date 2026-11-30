-- Prove2me | solution 1 for GlobalTheory.diffQuot_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:56:35.928286+00:00
-- url     : https://prove2.me/submissions/b1ace2ff-1f27-442c-8c3c-f73c1d929848

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_ee.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EquivariantSubspace
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiffQuotientBesselMapTendsto
import Theorems.hex_39.hex_fd.Thm_GlobalTheory_DiffQuot_smoothOnH_continuousOn
import Theorems.hex_61.hex_56.Thm_GlobalTheory_DiffQuot_exp_mem
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_DiffQuot_sm_smul
import Theorems.hex_6f.hex_f8.Thm_GlobalTheory_DiffQuot_sm_sub
import Theorems.hex_20.hex_7c.Thm_GlobalTheory_DiffQuot_sm_zero
import Theorems.hex_8c.hex_fd.Thm_GlobalTheory_DiffQuot_sm_translate
import Theorems.hex_51.hex_99.Thm_GlobalTheory_DiffQuot_sm_dsig
import Theorems.hex_8e.hex_6c.Thm_GlobalTheory_DiffQuot_dsigW_comb
import Theorems.hex_0d.hex_73.Thm_GlobalTheory_DiffQuot_dsigW_orbit_smooth
import Theorems.hex_d2.hex_73.Thm_GlobalTheory_DiffQuot_cw_tendsto
import Theorems.hex_d9.hex_35.Thm_GlobalTheory_DiffQuot_dsigW_zero
import Theorems.hex_ec.hex_49.Thm_GlobalTheory_DiffQuot_word_quot_tendsto
import Theorems.hex_e4.hex_0a.Thm_GlobalTheory_DiffQuot_orbit_hasDerivAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf Filter Topology
open scoped InnerProductSpace ContDiff
open GlobalTheory.DiffQuot
namespace GlobalTheory
theorem _root_.solution : ∀ (k r : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [CompleteSpace Wp] (σ : Mat k r → (H →L[ℂ] H)) (z : Fin (2 * r + k + 1) → ℂ) (ψ : Mat k r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (l : H → Wp) (x : H) (X : Mat k r), IsURepOn (GG k r) σ → IsBesselMapSm z ψ σ π l → IsSmoothVec σ x → InLieHpk k r X → Filter.Tendsto (fun t : ℝ => l ((t : ℂ)⁻¹ • (σ (NormedSpace.exp ((t : ℂ) • X)) x - x))) (nhdsWithin 0 {0}ᶜ) (nhds (l (dsig σ X x))) ∧ ContinuousOn (fun g => l (σ g x)) (GG k r) ∧ ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • X) ∈ GG k r ∧ σ (NormedSpace.exp ((t : ℂ) • X)) x - x = ∫ u in (0 : ℝ)..t, σ (NormedSpace.exp ((u : ℂ) • X)) (dsig σ X x) := by
  intro k r H _ _ _ Wp _ _ _ _ σ z ψ π l x X hσ hl hx hX
  have hd := sm_dsig hσ hx hX
  refine ⟨?_, ?_, ?_⟩
  · have hsm : ∀ t : ℝ, IsSmoothVec σ ((t : ℂ)⁻¹ • (σ (NormedSpace.exp ((t : ℂ) • X)) x - x)) :=
      fun t => sm_smul _ (sm_sub (sm_translate hσ hx (exp_mem hX t)) hx)
    have hT := cw_tendsto hl.2.2.2 (l := nhdsWithin (0 : ℝ) {0}ᶜ)
      (u := fun t : ℝ => (t : ℂ)⁻¹ • (σ (NormedSpace.exp ((t : ℂ) • X)) x - x) - dsig σ X x)
      (Filter.Eventually.of_forall fun t => sm_sub (hsm t) hd) (fun W hW => word_quot_tendsto hσ hx hX W hW)
    have h := hT.add_const (l (dsig σ X x))
    rw [zero_add] at h
    refine h.congr' (Filter.Eventually.of_forall fun t => ?_)
    have e := hl.1 _ (sm_sub (hsm t) hd) _ hd
    rw [sub_add_cancel] at e
    exact e.symm
  · intro g₀ hg₀
    have hsm0 := sm_translate hσ hx hg₀
    have hw : ∀ W : List (Mat k r), (∀ Y ∈ W, InLieHpk k r Y) →
        Tendsto (fun g => dsigW σ W (σ g x - σ g₀ x)) (nhdsWithin g₀ (GG k r)) (nhds 0) := by
      intro W hW
      have hc := smoothOnH_continuousOn (dsigW_orbit_smooth hσ hx W hW) g₀ hg₀
      have h := hc.tendsto.sub_const (dsigW σ W (σ g₀ x))
      rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with g hg
      have e := dsigW_comb hσ W hW 1 (sm_translate hσ hx hg) hsm0 (sm_zero σ)
      rw [dsigW_zero hσ W hW] at e
      simpa using e.symm
    have hT := cw_tendsto hl.2.2.2 (l := nhdsWithin g₀ (GG k r)) (u := fun g => σ g x - σ g₀ x)
      (by filter_upwards [self_mem_nhdsWithin] with g hg; exact sm_sub (sm_translate hσ hx hg) hsm0) hw
    have h := hT.add_const (l (σ g₀ x))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    have e := hl.1 _ (sm_sub (sm_translate hσ hx hg) hsm0) _ hsm0
    rw [sub_add_cancel] at e
    exact e.symm
  · intro t
    refine ⟨exp_mem hX t, ?_⟩
    have hcont : Continuous (fun u : ℝ => σ (NormedSpace.exp ((u : ℂ) • X)) (dsig σ X x)) :=
      continuous_iff_continuousAt.2 fun u => (orbit_hasDerivAt hσ hd hX u).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => orbit_hasDerivAt hσ hx hX u)
      (hcont.intervalIntegrable 0 t)]
    simp [hσ.1.1]
end GlobalTheory
