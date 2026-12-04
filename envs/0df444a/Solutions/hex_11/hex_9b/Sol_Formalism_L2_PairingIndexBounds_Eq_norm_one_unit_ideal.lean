-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.norm_one_unit_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:02:04.423412+00:00
-- url     : https://prove2.me/submissions/b70c9e36-f7db-428c-a288-6a09865eb145

import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Theorems.hex_f9.hex_57.Thm_Formalism_L2_PairingIndexBounds_Eq_vol_unit
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution : NormOneUnitIdeal D := by
  intro z
  letI := D.host.cmStar
  have hz : star (z : D.host.E) * (z : D.host.E) = 1 := (show _ ∧ _ from z.2).1
  have hint : ∀ a : 𝓞 D.host.E, star ((algebraMap (𝓞 D.host.E) D.host.E) a) ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := fun a =>
    ⟨RingOfIntegers.mapRingEquiv (IsCMField.complexConj D.host.E : D.host.E ≃+* D.host.E) a, rfl⟩
  have hz0 : (z : D.host.E) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hz
    exact zero_ne_one hz
  obtain ⟨L, hL⟩ : ∃ L : Submodule (𝓞 D.host.E) (Fin 1 → D.host.E),
      L = Submodule.span (𝓞 D.host.E) {(fun _ : Fin 1 => (z : D.host.E))} := ⟨_, rfl⟩
  have hmemL : ∀ y : Fin 1 → D.host.E, y ∈ L ↔ ∃ a : 𝓞 D.host.E, (algebraMap (𝓞 D.host.E) D.host.E) a * (z : D.host.E) = y 0 := by
    intro y
    rw [hL, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [Pi.smul_apply, Algebra.smul_def]⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, Pi.smul_apply, Algebra.smul_def]
      exact ha
  have hH : ∀ x y : Fin 1 → D.host.E, stdH D.host.E 1 x y = star (x 0) * y 0 := fun x y => by
    simp only [stdH, Fin.sum_univ_one]
  have hSD : SD D L := by
    unfold SD IsSDLat
    refine ⟨by rw [hL]; exact Submodule.fg_span_singleton _, ?_, ?_⟩
    · rw [hL, Submodule.span_span_of_tower, eq_top_iff]
      intro w _
      rw [Submodule.mem_span_singleton]
      refine ⟨w 0 * (z : D.host.E)⁻¹, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hz0]
    · intro y
      rw [hmemL]
      constructor
      · rintro ⟨b, hb⟩ x hx
        obtain ⟨a, ha⟩ := (hmemL x).1 hx
        have e : stdH D.host.E 1 x y = star ((algebraMap (𝓞 D.host.E) D.host.E) a) * (algebraMap (𝓞 D.host.E) D.host.E) b := by
          rw [hH, ← ha, ← hb, star_mul']
          linear_combination star ((algebraMap (𝓞 D.host.E) D.host.E) a) * (algebraMap (𝓞 D.host.E) D.host.E) b * hz
        rw [e]
        exact (algebraMap (𝓞 D.host.E) D.host.E).range.mul_mem (hint a) (RingHom.mem_range_self _ b)
      · intro H
        obtain ⟨c, hc⟩ := H (fun _ : Fin 1 => (z : D.host.E)) ((hmemL _).2 ⟨1, by rw [map_one, one_mul]⟩)
        refine ⟨c, ?_⟩
        rw [hc, hH]
        linear_combination y 0 * hz
  have hvol : DN.vol D L = Submodule.span (𝓞 D.host.E) {(z : D.host.E)} := by
    unfold DN.vol
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨U, hU, rfl⟩
      obtain ⟨a, ha⟩ := (hmemL _).1 (hU 0)
      rw [Matrix.det_fin_one, SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨a, by rw [Algebra.smul_def]; exact ha⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      apply Submodule.subset_span
      refine ⟨Matrix.of fun _ _ => (z : D.host.E), fun j => ?_, by rw [Matrix.det_fin_one, Matrix.of_apply]⟩
      rw [hL]
      exact Submodule.subset_span rfl
  have h1 := vol_unit D hSD
  rw [hvol] at h1
  exact ⟨CU.cS D (Submodule.span (𝓞 D.host.E) {(z : D.host.E)}), fun x => Iff.rfl, h1⟩
end Formalism.L2.PairingIndexBounds.Eq
