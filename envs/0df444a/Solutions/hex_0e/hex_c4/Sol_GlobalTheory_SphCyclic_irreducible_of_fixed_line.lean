-- Prove2me | solution 1 for GlobalTheory.SphCyclic.irreducible_of_fixed_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:20.486157+00:00
-- url     : https://prove2.me/submissions/674a7dbd-de09-46d9-8e30-011f41d8cf94

import Mathlib
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIntegralGLMulRightComplexProductSigma
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.SphCyclic
namespace GlobalTheory.SphCyclic
theorem _root_.solution {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (hsm : ∀ x, IsOpen {g | ρ g x = x}) (v : V) (hv : ∀ k ∈ K, ρ k v = v)
    (hcyc : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤)
    (hline : ∀ x, (∀ k ∈ K, ρ k x = x) → ∃ c : ℂ, x = c • v)
    (W : Submodule ℂ V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  have hmul : ∀ g h x, ρ (g * h) x = ρ g (ρ h x) := fun g h x => by rw [map_mul]; rfl
  rw [or_iff_not_imp_left]
  intro hne
  obtain ⟨w₀, hw₀, hw0⟩ := (Submodule.ne_bot_iff W).1 hne
  obtain ⟨g, hg⟩ : ∃ g, inner ℂ (ρ g v) w₀ ≠ 0 := by
    by_contra h
    push Not at h
    have : ∀ x ∈ Submodule.span ℂ (Set.range fun g => ρ g v), inner ℂ x w₀ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨g, rfl⟩ := hx; exact h g
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact hw0 (inner_self_eq_zero.1 (this w₀ (hcyc ▸ Submodule.mem_top)))
  set w := ρ g⁻¹ w₀ with hw
  have hwW : w ∈ W := hW _ _ hw₀
  have hvw : inner ℂ v w ≠ 0 := by
    rw [← (ρ g).inner_map_map, hw, ← hmul, mul_inv_cancel, map_one]
    exact hg
  have hlc : IsLocallyConstant fun g : G => ρ g w := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have h1 : IsOpen {b : G | ρ (a⁻¹ * b) w = w} := (hsm w).preimage (continuous_const_mul a⁻¹)
    filter_upwards [h1.mem_nhds (show a ∈ {b : G | ρ (a⁻¹ * b) w = w} by simp)] with b hb
    rw [← mul_inv_cancel_left a b, hmul, hb]
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hfin : (Set.range fun k : K => ρ k w).Finite :=
    (hlc.comp_continuous continuous_subtype_val).range_finite
  set u := ∑ y ∈ hfin.toFinset, y with hu
  have huW : u ∈ W := W.sum_mem fun y hy => by
    obtain ⟨k, rfl⟩ := hfin.mem_toFinset.1 hy
    exact hW _ _ hwW
  have hufix : ∀ k ∈ K, ρ k u = u := by
    intro k hk
    rw [hu, map_sum]
    refine Finset.sum_bij (fun y _ => ρ k y) ?_ ?_ ?_ fun _ _ => rfl
    · intro y hy
      obtain ⟨l, rfl⟩ := hfin.mem_toFinset.1 hy
      exact hfin.mem_toFinset.2 ⟨⟨k, hk⟩ * l, hmul _ _ _⟩
    · intro y _ z _ h
      exact (ρ k).injective h
    · intro y hy
      obtain ⟨l, rfl⟩ := hfin.mem_toFinset.1 hy
      refine ⟨_, hfin.mem_toFinset.2 ⟨⟨k, hk⟩⁻¹ * l, rfl⟩, ?_⟩
      show ρ k (ρ (k⁻¹ * l) w) = _
      rw [← hmul, mul_inv_cancel_left]
  have hvu : inner ℂ v u ≠ 0 := by
    rw [hu, inner_sum, Finset.sum_congr rfl (g := fun _ => inner ℂ v w), Finset.sum_const, nsmul_eq_mul]
    · refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨_, hfin.mem_toFinset.2 ⟨1, rfl⟩⟩)) hvw
    · intro y hy
      obtain ⟨l, rfl⟩ := hfin.mem_toFinset.1 hy
      conv_lhs => rw [← hv l l.2]
      exact (ρ l).inner_map_map _ _
  obtain ⟨c, hc⟩ := hline u hufix
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hvu (by rw [hc]; simp)
  have hvW : v ∈ W := (W.smul_mem_iff hc0).1 (hc ▸ huW)
  rw [eq_top_iff, ← hcyc, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact hW _ _ hvW
end GlobalTheory.SphCyclic
