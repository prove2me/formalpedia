-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbcKillN.exists_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:05:22.514237+00:00
-- url     : https://prove2.me/submissions/cc3ec4df-1d92-4540-b370-8cd4a844952a

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
import Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
import Theorems.hex_bc.hex_f6.Thm_GlobalTheory_CompanionTheory_LbcKillN_fil_step
import Theorems.hex_64.hex_ab.Thm_GlobalTheory_CompanionTheory_LbcKillN_fil_top
import Theorems.hex_f7.hex_22.Thm_GlobalTheory_CompanionTheory_LbcKillN_contr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbcKillN
variable {G : Type} [Group G]
variable {J Jm Jt Jp Nl T Nu : Subgroup G} {ψ : MulAut G}
namespace GlobalTheory.CompanionTheory.LbcKillN
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (hmJ : Jm ≤ J) (htJ : Jt ≤ J) (hpJ : Jp ≤ J) (hmN : Jm ≤ Nl) (htT : Jt ≤ T) (hpN : Jp ≤ Nu)
    (hfact : ∀ x ∈ J, ∃ a ∈ Jm, ∃ b ∈ Jt, ∃ c ∈ Jp, x = a * b * c)
    (huniq : ∀ a ∈ Nl, ∀ a' ∈ Nl, ∀ b ∈ T, ∀ b' ∈ T, ∀ c ∈ Nu, ∀ c' ∈ Nu,
      a * b * c = a' * b' * c' → a = a' ∧ b = b' ∧ c = c')
    (hψp : ∀ x ∈ Jp, ψ x ∈ Jp) (hψm : ∀ x ∈ Jm, ψ⁻¹ x ∈ Jm) (hψt : ∀ x ∈ Jt, ψ⁻¹ x ∈ Jt)
    (hψNl : ∀ x ∈ Jm, ψ x ∈ Nl) (hψT : ∀ x ∈ Jt, ψ x ∈ T)
    (hψc : Continuous ψ) (hcpt : IsCompact (Jp : Set G))
    (hsh : ∀ g : G, (∀ n : ℕ, ∃ x ∈ Jp, (ψ ^ n) x = g) → g = 1) {c : G} (hc : c ∈ J) :
    ∃ p ∈ Jp, ∃ τ ∈ Jt, ∃ a ∈ Jm, c * ψ p = p * τ * a := by
  have hf0 : ∀ w, ∃ p, w ∈ Jp → (p ∈ Jp ∧ ∃ τ ∈ Jt, ∃ a ∈ Jm, c * w = p * τ * a) := by
    intro w
    by_cases hw : w ∈ Jp
    · obtain ⟨a, ha, b, hb, d, hd, e⟩ := hfact ((c * w)⁻¹) (inv_mem (mul_mem hc (hpJ hw)))
      refine ⟨d⁻¹, fun _ => ⟨inv_mem hd, b⁻¹, inv_mem hb, a⁻¹, inv_mem ha, ?_⟩⟩
      rw [← inv_inv (c * w), e]
      group
    · exact ⟨1, fun h => absurd h hw⟩
  choose f hf using hf0
  let V : ℕ → Subgroup G := fun n => Jp.map (ψ ^ n).toMonoidHom
  have memV : ∀ n g, g ∈ V n ↔ ∃ x ∈ Jp, (ψ ^ n) x = g := fun n g => by
    simp [V, Subgroup.mem_map]
  have hV0 : V 0 = Jp := by
    ext g
    rw [memV]
    simp
  have hVs : ∀ n, V (n + 1) = (V n).map ψ.toMonoidHom := by
    intro n
    ext g
    simp only [memV, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(ψ ^ n) x, (memV _ _).2 ⟨x, hx, rfl⟩, by rw [pow_succ']; rfl⟩
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (memV _ _).1 hy
      exact ⟨x, hx, by rw [pow_succ']; rfl⟩
  have hFil : ∀ n, Fil Jm Jt Jp (V n) := by
    intro n
    induction n with
    | zero => rw [hV0]; exact fil_top hmJ htJ hpJ hfact
    | succ n ih =>
      rw [hVs]
      exact fil_step hmJ htJ hpJ hmN htT hpN hfact huniq hψp hψm hψt hψNl hψT ih
  have hanti : ∀ n, V (n + 1) ≤ V n := by
    intro n g hg
    obtain ⟨x, hx, rfl⟩ := (memV _ _).1 hg
    exact (memV _ _).2 ⟨ψ x, hψp x hx, by rw [pow_succ]; rfl⟩
  let s : ℕ → G := fun n => (fun w => ψ (f w))^[n] 1
  have s0 : s 0 = 1 := rfl
  have ss : ∀ n, s (n + 1) = ψ (f (s n)) := fun n => Function.iterate_succ_apply' _ _ _
  have hsJ : ∀ n, s n ∈ Jp := by
    intro n
    induction n with
    | zero => exact one_mem _
    | succ n ih => rw [ss]; exact hψp _ (hf _ ih).1
  have hsV : ∀ n, (s n)⁻¹ * s (n + 1) ∈ V n := by
    intro n
    induction n with
    | zero => rw [hV0, s0, inv_one, one_mul]; exact hsJ 1
    | succ n ih =>
      rw [hVs]
      refine ⟨_, contr hmN htT hpN huniq hf (hFil n) (hsJ n) (hsJ (n + 1)) ih, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv]
      rw [← ss n, ← ss (n + 1)]
  have hcont : ∀ n : ℕ, Continuous (ψ ^ n : MulAut G) := by
    intro n
    induction n with
    | zero => simpa using continuous_id
    | succ n ih =>
      have : ((ψ ^ (n + 1) : MulAut G) : G → G) = ψ ∘ (ψ ^ n : MulAut G) := by
        rw [pow_succ']; rfl
      rw [this]
      exact hψc.comp ih
  let C : ℕ → Set G := fun n => (fun x => s n * (ψ ^ n) x) '' (Jp : Set G)
  have memC : ∀ n g, g ∈ C n ↔ (s n)⁻¹ * g ∈ V n := by
    intro n g
    rw [memV]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx, by simp [e]⟩
  have hCc : ∀ n, IsCompact (C n) := fun n => hcpt.image (continuous_const.mul (hcont n))
  have hne : (⋂ n, C n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C ?_ ?_ (hCc 0)
      (fun n => (hCc n).isClosed)
    · intro n g hg
      rw [memC] at hg ⊢
      have := mul_mem (hsV n) (hanti n hg)
      simpa [mul_assoc] using this
    · intro n
      exact ⟨_, 1, one_mem _, rfl⟩
  obtain ⟨w, hw⟩ := hne
  have hw1 : ∀ n, (s n)⁻¹ * w ∈ V n := fun n => (memC n w).1 (Set.mem_iInter.1 hw n)
  have hwJ : w ∈ Jp := by
    have := hw1 0
    rwa [hV0, s0, inv_one, one_mul] at this
  have h1 : ∀ n, w⁻¹ * s n ∈ V n := fun n => by
    simpa using inv_mem (hw1 n)
  have h2 : ∀ n, (ψ (f w))⁻¹ * s (n + 1) ∈ V (n + 1) := by
    intro n
    rw [hVs, ss]
    exact ⟨_, contr hmN htT hpN huniq hf (hFil n) hwJ (hsJ n) (h1 n), by simp [map_mul]⟩
  have h3 : ∀ n, w⁻¹ * ψ (f w) ∈ V (n + 1) := by
    intro n
    have := mul_mem (h1 (n + 1)) (inv_mem (h2 n))
    simpa [mul_assoc] using this
  have hfix : w⁻¹ * ψ (f w) = 1 := hsh _ fun n => (memV _ _).1 (hanti n (h3 n))
  have hw' : ψ (f w) = w := (inv_mul_eq_one.1 hfix).symm
  obtain ⟨hp, τ, hτ, a, ha, e⟩ := hf w hwJ
  exact ⟨f w, hp, τ, hτ, a, ha, by rw [hw']; exact e⟩
end GlobalTheory.CompanionTheory.LbcKillN
