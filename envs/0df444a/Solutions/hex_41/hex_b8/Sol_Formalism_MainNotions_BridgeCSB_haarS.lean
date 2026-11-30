-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.haarS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:09:55.304386+00:00
-- url     : https://prove2.me/submissions/aaa2910d-2de9-42ac-aacb-c0426c67a615

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_d6.hex_2d.Thm_Formalism_MainNotions_BridgeCSB_continuous_mulP
import Theorems.hex_f9.hex_e3.Thm_Formalism_MainNotions_BridgeCSB_self_mul_dag
import Theorems.hex_a7.hex_39.Thm_Formalism_MainNotions_BridgeCSB_continuous_splitP
import Theorems.hex_05.hex_77.Thm_Formalism_MainNotions_BridgeCSB_splitPair_mulPair
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_BridgeCSB_isClosed_N
import Theorems.hex_45.hex_74.Thm_Formalism_MainNotions_BridgeCSB_isClosed_UW
import Theorems.hex_8d.hex_bd.Thm_Formalism_MainNotions_BridgeCSB_continuous_lmulM
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_a6.hex_4b.Thm_Formalism_QuantumDeterminants_uWNormal
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) {μW μN : Measure (Mt k r)}
    (hW : IsHaarOn (UWset k r z) μW) (hN : IsHaarOn (Nset k r) μN) :
    IsHaarOn (Sset k r z) ((μW.prod μN).map mulP) := by
  have := hW.1
  have := hN.1
  have mP : Measurable (mulP (k := k) (r := r)) := continuous_mulP.measurable
  have aW : ∀ᵐ x ∂μW, Matrix.of x ∈ UWset k r z := by rw [ae_iff]; exact hW.2.2.1
  have aN : ∀ᵐ x ∂μN, Matrix.of x ∈ Nset k r := by rw [ae_iff]; exact hN.2.2.1
  have hae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r :=
    (Measure.quasiMeasurePreserving_fst.ae aW).and (Measure.quasiMeasurePreserving_snd.ae aN)
  have hmap : ((μW.prod μN).map mulP).map splitP = μW.prod μN := by
    rw [Measure.map_map continuous_splitP.measurable mP]
    conv_rhs => rw [← Measure.map_id (μ := μW.prod μN)]
    exact Measure.map_congr (hae.mono fun p hp => splitPair_mulPair hp.1 hp.2)
  refine ⟨SigmaFinite.of_map _ continuous_splitP.aemeasurable (by rw [hmap]; infer_instance), ?_, ?_, ?_⟩
  · intro h0
    rw [h0, Measure.map_zero] at hmap
    have h1 : (μW.prod μN) (Set.univ ×ˢ Set.univ) = 0 := by rw [← hmap]; rfl
    rw [Measure.prod_prod, mul_eq_zero, Measure.measure_univ_eq_zero, Measure.measure_univ_eq_zero] at h1
    exact h1.elim hW.2.1 hN.2.1
  · set M : Set (Mt k r) := splitP ⁻¹' ({x : Mt k r | Matrix.of x ∈ UWset k r z} ×ˢ {x : Mt k r | Matrix.of x ∈ Nset k r}) with hM
    have hMm : MeasurableSet M :=
      continuous_splitP.measurable ((isClosed_UW z).measurableSet.prod isClosed_N.measurableSet)
    have hsub : {x : Mt k r | Matrix.of x ∉ Sset k r z} ⊆ Mᶜ := by
      intro x hx hxM
      apply hx
      obtain ⟨h1, h2⟩ := hxM
      refine ⟨_, h1, _, h2, ?_⟩
      show Matrix.of x = Matrix.of (hPart x) * (Matrix.of (dag (hPart x)) * Matrix.of x)
      rw [← Matrix.mul_assoc]
      have := self_mul_dag h1.1
      rw [show Matrix.of (hPart x) * Matrix.of (dag (hPart x)) = (1 : Matrix _ _ ℂ) from this, Matrix.one_mul]
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply mP hMm.compl]
    have : ∀ᵐ p ∂(μW.prod μN), (mulP p : Mt k r) ∈ M := hae.mono fun p hp => by
      show splitP (mulP p) ∈ ({x : Mt k r | Matrix.of x ∈ UWset k r z} ×ˢ {x : Mt k r | Matrix.of x ∈ Nset k r})
      rw [splitPair_mulPair hp.1 hp.2]
      exact ⟨hp.1, hp.2⟩
    rw [ae_iff] at this
    exact this
  · intro s hs
    obtain ⟨h0, hh0, n0, hn0, rfl⟩ := hs
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hl : Measurable (lmulM (k := k) (r := r) (h0 * n0)) := (continuous_lmulM _).measurable
    rw [lintegral_map hf hl, lintegral_map (f := fun x => f (lmulM (h0 * n0) x)) (hf.comp hl) mP, lintegral_map hf mP,
      lintegral_prod (fun p => f (lmulM (h0 * n0) (mulP p))) ((hf.comp hl).comp mP).aemeasurable,
      lintegral_prod (fun p => f (mulP p)) (hf.comp mP).aemeasurable]
    set F : Mt k r → ℝ≥0∞ := fun h => ∫⁻ n, f (mulP (h, n)) ∂μN with hFd
    have hF : Measurable F := (hf.comp mP).lintegral_prod_right'
    have step1 : ∀ᵐ h ∂μW, ∫⁻ n, f (lmulM (h0 * n0) (mulP (h, n))) ∂μN = F (lmulM h0 h) := by
      refine aW.mono fun h hh => ?_
      have hu := isUnit_of_uh hh.1
      have hn1 : (Matrix.of h)⁻¹ * n0 * Matrix.of h ∈ Nset k r := by
        have := (uWNormal k r z hz _ (uw_inv hh) n0 hn0).1
        rwa [Matrix.nonsing_inv_nonsing_inv _ hu] at this
      have hm1 : Measurable fun n : Mt k r => f (mulP (lmulM h0 h, n)) :=
        hf.comp (mP.comp (measurable_const.prodMk measurable_id))
      show _ = ∫⁻ n, f (mulP (lmulM h0 h, n)) ∂μN
      conv_rhs => rw [← hN.2.2.2 _ hn1, lintegral_map hm1 (continuous_lmulM _).measurable]
      refine lintegral_congr fun n => congrArg f ?_
      show (h0 * n0 * (Matrix.of h * Matrix.of n) : Matrix _ _ ℂ) =
        h0 * Matrix.of h * ((Matrix.of h)⁻¹ * n0 * Matrix.of h * Matrix.of n)
      have e : Matrix.of h * (Matrix.of h)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
      calc (h0 * n0 * (Matrix.of h * Matrix.of n) : Matrix _ _ ℂ)
          = h0 * (1 * n0) * (Matrix.of h * Matrix.of n) := by rw [Matrix.one_mul]
        _ = h0 * (Matrix.of h * (Matrix.of h)⁻¹ * n0) * (Matrix.of h * Matrix.of n) := by rw [e]
        _ = _ := by simp only [Matrix.mul_assoc]
    calc ∫⁻ h, ∫⁻ n, f (lmulM (h0 * n0) (mulP (h, n))) ∂μN ∂μW = ∫⁻ h, F (lmulM h0 h) ∂μW := lintegral_congr_ae step1
      _ = ∫⁻ h, F h ∂(μW.map (lmulM h0)) := (lintegral_map hF (continuous_lmulM _).measurable).symm
      _ = ∫⁻ h, F h ∂μW := by rw [hW.2.2.2 h0 hh0]
end Formalism.MainNotions.BridgeCSB
