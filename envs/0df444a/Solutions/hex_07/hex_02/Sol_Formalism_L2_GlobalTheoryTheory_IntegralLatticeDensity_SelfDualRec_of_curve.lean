-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SelfDualRec_of_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:15:52.132578+00:00
-- url     : https://prove2.me/submissions/158baa1b-0faa-482f-bb6a-258904ffd706

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Theorems.hex_e6.hex_39.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_alg_step
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_ca.hex_c0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_mem_La_of
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_73.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_YY_lower
import Theorems.hex_ea.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_emb_conj
import Theorems.hex_ad.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_exists_int_mul
import Theorems.hex_65.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_lam_mem
import Theorems.hex_94.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_sum_tau_trace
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (hC : CurveSelfDualRec) : SelfDualRec := by
  intro D cc hcc δ _ h0 N N' L L' hA v hv
  set ℓ : Matrix (Fin N') (Fin N) D.host.E → ℂ := fun Y =>
    ∑ τ, ∑ i, ∑ j, v τ i j * starRingEnd ℂ (embT D τ (Y i j)) with hℓdef

  have hℓ : ∀ Y ∈ YYl D L L', ∃ c ∈ cc, ℓ Y = δ * D.host.φ₀ (((c : D.host.K) : D.host.E)) := by
    intro Y hY
    apply FL.lam_mem
    apply hC D cc hcc δ h0
    intro w hw
    obtain ⟨b, hb⟩ := hv (w • embV D (tor0 D cc δ) Y)
      (AddSubgroup.subset_closure ⟨w, hw, Y, hY, rfl⟩)
    refine ⟨b, ?_⟩
    rw [← hb]
    congr 1
    unfold Hf
    congr 1
    simp only [ℓ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, embV, tor0]
    ring

  obtain ⟨M, hM, hMY⟩ := FL.YY_lower D L L' hA.2.2.1 hA.2.2.2
  have hcoord : ∀ i j, ∃ x : D.host.E, ∀ τ, v τ i j = δ * embT D τ x := by
    intro i j
    apply SD.coord D δ h0
    intro y
    obtain ⟨m, hm, hmy⟩ := FL.exists_int_mul D {D.host.conj y}
    have hy' := hmy _ (Finset.mem_singleton_self _)
    set A : Matrix (Fin N') (Fin N) D.host.E :=
      Matrix.of fun i' j' => if i' = i ∧ j' = j then (m : D.host.E) * D.host.conj y else 0
    have hAint : ∀ i' j', IsIntegral ℤ (A i' j') := by
      intro i' j'
      simp only [A, Matrix.of_apply]
      split_ifs
      · exact hy'
      · exact isIntegral_zero
    obtain ⟨c, hc, hcY⟩ := hℓ _ (hMY A hAint)
    have hMm : ((M * m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hM hm
    have hval : ℓ ((M : D.host.E) • A) = ((M * m : ℤ) : ℂ) * ∑ τ, v τ i j * embT D τ y := by
      simp only [ℓ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp only [A, Matrix.smul_apply, Matrix.of_apply, and_self, if_true, smul_eq_mul,
          map_mul, map_intCast, FL.emb_conj, Complex.conj_conj, map_intCast]
        push_cast; ring
      · intro j' _ hj'
        simp [A, hj']
      · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [A, hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨((c : D.host.K)) / ((M * m : ℤ) : D.host.K), ?_⟩
    rw [hval] at hcY
    rw [IntermediateField.coe_div, map_div₀]
    have e2 : D.host.φ₀ ((((M * m : ℤ) : D.host.K)) : D.host.E) = ((M * m : ℤ) : ℂ) := by
      simp
    rw [e2]
    field_simp
    linear_combination hcY
  choose X hXv using hcoord

  have hXc : ∀ Y ∈ YYl D L L', ∃ c ∈ cc, hYY D (Matrix.of X) Y = ((c : 𝓞 D.host.K) : D.host.K) := by
    intro Y hY
    obtain ⟨c, hc, hcY⟩ := hℓ Y hY
    refine ⟨c, hc, ?_⟩
    have e1 : ℓ Y = δ * D.host.φ₀ ((hYY D (Matrix.of X) Y : D.host.K) : D.host.E) := by
      unfold hYY
      rw [← FL.sum_tau_trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [map_sum, map_mul, FL.emb_conj, Finset.mul_sum, Matrix.of_apply, hXv]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1] at hcY
    exact Subtype.ext (D.host.φ₀.injective (mul_left_cancel₀ h0 hcY))

  have hXS := SD.alg_step cc hcc.1 L L' hA (Matrix.of X) hXc
  have hv' : v = (fun τ i j => δ * embT D τ ((Matrix.of X) i j) : VC D N N') := by
    funext τ i j
    exact hXv i j τ
  rw [hv']
  exact SD.mem_La_of hXS
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
