-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.SpinMap.exists_spin_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:29:00.562535+00:00
-- url     : https://prove2.me/submissions/c8506bc4-89cd-43b6-8bc3-14c2a70515ea

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_c2.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpanStatement
import Definitions.hex_03.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeight
import Theorems.hex_47.hex_62.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_tw_rel
import Theorems.hex_82.hex_01.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_lowL_single
import Theorems.hex_38.hex_88.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_stable_all
import Theorems.hex_05.hex_bc.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_diag_word
import Theorems.hex_3f.hex_40.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_exists_factor
import Theorems.hex_ff.hex_cd.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_isCompl_perp
import Theorems.hex_a0.hex_f4.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_perp_stable
import Theorems.hex_e6.hex_a1.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_glrel_map
import Theorems.hex_3c.hex_2e.Thm_GlobalTheory_CompanionTheory_RealCount_SpinMap_sum_lw
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_71.hex_75.Thm_GlobalTheory_T_lowering_words_span
import Theorems.hex_50.hex_c3.Thm_GlobalTheory_T_spin_gl_relations_adjoint
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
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
open Matrix Finset
open scoped InnerProductSpace ComplexOrder
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.SpinMap
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.SpinMap
theorem _root_.solution : ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin n → Fin n → Matrix ι ι ℂ), IsCliff c →
    ∀ q : ι → ℂ, q ≠ 0 → (∀ a, spinM c a a *ᵥ q = ((-(rhoV n a) : ℝ) : ℂ) • q) →
    (∀ a b, a < b → spinM c b a *ᵥ q = 0) →
    ∀ {Z : Type} [AddCommGroup Z] [Module ℂ Z] (E : Fin n → Fin n → Module.End ℂ Z), Formalism.REAL.GlRel E →
    ∀ (ν : Fin n → ℝ) (z : Z), (∀ a, E a a z = ((ν a - rhoV n a : ℝ) : ℂ) • z) →
    (∀ i j : Fin n, (j : ℕ) = i + 1 → ((E i j) ^ 2) z = 0) →
    ∃ φ : (ι → ℂ) →ₗ[ℂ] Z, φ q = z ∧ (∀ a b, a < b → ∀ f, φ (spinM c a b *ᵥ f) = E a b (φ f)) ∧
      ∀ a f, φ (spinM c a a *ᵥ f) = E a a (φ f) - ((ν a : ℝ) : ℂ) • φ f := by
  classical
  intro n ι _ _ c hc q hq0 hqd hql Z _ _ E hE ν z hzd hz2
  obtain ⟨hrel, hherm⟩ := GlobalTheory.T.spin_gl_relations_adjoint c hc
  let S : Fin n → Fin n → Module.End ℂ (ι → ℂ) := fun a b => Matrix.toLinAlgEquiv' (spinM c a b)
  have hSapp : ∀ a b f, S a b f = spinM c a b *ᵥ f := fun a b f => Matrix.toLinAlgEquiv'_apply _ _
  have hS : Formalism.REAL.GlRel S := glrel_map (Matrix.toLinAlgEquiv' (R := ℂ) (n := ι)) hrel
  have hwS := tw_rel hS
  have hwE := tw_rel hE
  have hker : LinearMap.ker (lowL (tw S) q) ≤ LinearMap.ker (lowL (tw E) z) := by
    intro d hd
    rw [LinearMap.mem_ker] at hd ⊢
    let coef : List (Fin n × Fin n) → ℂ := fun l => if h : ∀ p ∈ l, p.2 < p.1 then d ⟨l, h⟩ else 0
    have hcoef : ∀ t : Lw n, coef t.1 = d t := fun t => dif_pos t.2
    have key := GlobalTheory.T.lowering_words_span (tw S) (tw E) hwS hwE q hq0
      (fun a => by
        simp only [tw, LinearMap.neg_apply, hSapp, hqd a]
        push_cast
        simp)
      (fun a b hab => by simp only [tw, LinearMap.neg_apply, hSapp, hql a b hab, neg_zero]) z
      (fun i j hij => by
        have : tw E j i = - E i j := rfl
        rw [this, neg_sq]
        exact hz2 i j hij)
      (d.support.map (Function.Embedding.subtype _)) coef
      (by
        intro l hl
        obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hl
        exact t.2)
      (by
        have := sum_lw d (fun l => wd (tw S) l q) coef hcoef
        rw [lowL, Finsupp.linearCombination_apply] at hd
        exact this.trans hd)
    have := sum_lw d (fun l => wd (tw E) l z) coef hcoef
    rw [lowL, Finsupp.linearCombination_apply]
    exact this.symm.trans key
  have hcompl := isCompl_perp (LinearMap.range (lowL (tw S) q))
  obtain ⟨φ, hφ1, hφ2⟩ := exists_factor _ _ hker _ hcompl
  have hd' : ∀ a, ∃ m : ℂ, S a a q = m • q := fun a => ⟨_, by rw [hSapp]; exact hqd a⟩
  have hl' : ∀ a b, a < b → S b a q = 0 := fun a b hab => by rw [hSapp]; exact hql a b hab
  have hQ : ∀ a b, ∀ k ∈ perp (LinearMap.range (lowL (tw S) q)),
      S a b k ∈ perp (LinearMap.range (lowL (tw S) q)) := by
    intro a b k hk
    rw [hSapp]
    refine perp_stable _ _ (fun r hr => ?_) hk
    rw [hherm, ← hSapp]
    exact stable_all hS q hd' hl' b a hr
  have hword : ∀ l : Lw n, φ (wd (tw S) l.1 q) = wd (tw E) l.1 z := fun l => by
    have := hφ1 (Finsupp.single l 1)
    simpa [lowL_single] using this
  have key : ∀ (A : Module.End ℂ (ι → ℂ)) (B : Module.End ℂ Z),
      (∀ l : Lw n, φ (A (wd (tw S) l.1 q)) = B (wd (tw E) l.1 z)) →
      (∀ k ∈ perp (LinearMap.range (lowL (tw S) q)), A k ∈ perp (LinearMap.range (lowL (tw S) q))) →
      ∀ f, φ (A f) = B (φ f) := by
    intro A B h1 h2 f
    have hf : f ∈ LinearMap.range (lowL (tw S) q) ⊔ perp (LinearMap.range (lowL (tw S) q)) := by
      rw [hcompl.sup_eq_top]; trivial
    obtain ⟨_, ⟨d, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.1 hf
    have hlin : φ ∘ₗ A ∘ₗ lowL (tw S) q = B ∘ₗ lowL (tw E) z := by
      refine Finsupp.lhom_ext fun l b => ?_
      simp only [LinearMap.comp_apply, lowL_single, map_smul, h1]
    have := LinearMap.congr_fun hlin d
    simp only [LinearMap.comp_apply] at this
    rw [map_add, map_add, map_add, hφ2 _ (h2 k hk), hφ2 k hk, hφ1, this]
    simp
  refine ⟨φ, ?_, ?_, ?_⟩
  · simpa using hword ⟨[], by simp⟩
  · intro a b hab f
    rw [← hSapp]
    refine key (S a b) (E a b) (fun l => ?_) (hQ a b) f
    have hlow : ∀ p ∈ (b, a) :: l.1, p.2 < p.1 := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hab
      · exact l.2 p hp
    have := hword ⟨(b, a) :: l.1, hlow⟩
    simp only [wd_cons, Module.End.mul_apply, tw, LinearMap.neg_apply, map_neg] at this
    exact neg_injective this
  · intro a f
    rw [← hSapp]
    have := key (S a a) (E a a - ((ν a : ℝ) : ℂ) • 1) (fun l => ?_) (hQ a a) f
    · simpa using this
    · obtain ⟨m, hm⟩ := diag_word hS hE q z (fun a => ((-(rhoV n a) : ℝ) : ℂ)) (fun a => ((ν a : ℝ) : ℂ))
        (fun a => by rw [hSapp]; exact hqd a)
        (fun a => by rw [hzd]; congr 1; push_cast; ring) l.1
      rw [(hm a).1, map_smul, hword l]
      simp [(hm a).2, add_smul]
end GlobalTheory.CompanionTheory.RealCount.SpinMap
