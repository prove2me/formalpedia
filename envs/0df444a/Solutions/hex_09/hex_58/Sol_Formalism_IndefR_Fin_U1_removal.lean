-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.removal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:49.497306+00:00
-- url     : https://prove2.me/submissions/2b224430-7d3a-4423-98c8-609399b9ff99

import Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Theorems.hex_a2.hex_b5.Thm_Formalism_IndefR_Fin_U1_finite_adele_fst_mul
import Theorems.hex_e6.hex_f5.Thm_Formalism_IndefR_Fin_U1_finite_adele_fst_add
import Theorems.hex_e9.hex_91.Thm_Formalism_IndefR_Fin_U1_finite_adele_fst_sub
import Theorems.hex_a6.hex_0c.Thm_Formalism_IndefR_Fin_U1_finite_adele_fst_one
import Theorems.hex_0a.hex_95.Thm_Formalism_IndefR_Fin_U1_finite_adele_snd_mul
import Theorems.hex_13.hex_62.Thm_Formalism_IndefR_Fin_U1_finite_adele_snd_add
import Theorems.hex_d4.hex_97.Thm_Formalism_IndefR_Fin_U1_finite_adele_snd_sub
import Theorems.hex_59.hex_4f.Thm_Formalism_IndefR_Fin_U1_finite_adele_snd_one
import Theorems.hex_e7.hex_8e.Thm_Formalism_IndefR_Fin_U1_finite_adele_snd_algebraMap
import Theorems.hex_fe.hex_df.Thm_Formalism_IndefR_Fin_U1_epv_fst
import Theorems.hex_10.hex_88.Thm_Formalism_IndefR_Fin_U1_epv_self
import Theorems.hex_89.hex_c1.Thm_Formalism_IndefR_Fin_U1_epv_ne
import Theorems.hex_19.hex_4d.Thm_Formalism_IndefR_Fin_U1_epv_sq
import Theorems.hex_77.hex_41.Thm_P2M_Formalism_IndefR_Fin_U1_exists_splitIdem__0f1ea856796e
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d9.hex_d1.Thm_Formalism_IndefR_Fin_U1_mkU_val
import Theorems.hex_a3.hex_89.Thm_Formalism_IndefR_Fin_U1_sq_of_nonint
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.IndefR.Fin.U1.mkU_val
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7} (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
include hδ hδ0 hΔ
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution (lam : FirstPropositionFrame D →* Circle)
    (hsplit : ∀ e, IsSplitIdem D e → ∀ x : FirstPropositionFrame D, SuppAtU D e (x : (AE D)ˣ) → lam x = 1)
    (S : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (hS : ∀ v ∉ S, ‖(2 : v.adicCompletion D.host.F)‖ = 1 ∧
      ‖algebraMap D.host.F (v.adicCompletion D.host.F) Δ‖ = 1) :
    ∀ (T : Finset (HeightOneSpectrum (𝓞 D.host.F))) (a b : AF D.host.F) (h : a * a - DA Δ * (b * b) = 1),
      (∀ v, v ∉ S → ¬ (‖a.2 v‖ ≤ 1 ∧ ‖b.2 v‖ ≤ 1) → v ∈ T) →
      ∃ (a' b' : AF D.host.F) (h' : a' * a' - DA Δ * (b' * b') = 1),
        lam (mkU δ hδ Δ hΔ h') = lam (mkU δ hδ Δ hΔ h) ∧ a'.1 = a.1 ∧ b'.1 = b.1 ∧
        (∀ v ∈ S, a'.2 v = a.2 v ∧ b'.2 v = b.2 v) ∧ ∀ v ∉ S, ‖a'.2 v‖ ≤ 1 ∧ ‖b'.2 v‖ ≤ 1 := by
  classical
  have hAF : ∀ x y : AF D.host.F, x.1 = y.1 → (∀ w, x.2 w = y.2 w) → x = y := by
    intro x y h1 h2
    refine Prod.ext h1 ?_
    apply RestrictedProduct.ext
    exact h2
  obtain ⟨ι, hι⟩ : ∃ f : AF D.host.F →+* AE D, f = algebraMap (AF D.host.F) (AE D) := ⟨_, rfl⟩
  have hιt : ∀ z : AF D.host.F, ι z = z ⊗ₜ[D.host.F] (1 : D.host.E) := by intro z; rw [hι]; rfl
  obtain ⟨dd, hdd⟩ : ∃ d : AE D, d = (1 : AF D.host.F) ⊗ₜ[D.host.F] δ := ⟨_, rfl⟩
  have hpt : ∀ p q : AF D.host.F, pt δ p q = ι p + ι q * dd := by
    intro p q
    rw [hιt, hιt, hdd, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  intro T
  refine Finset.induction_on T ?_ ?_
  · intro a b h hT
    refine ⟨a, b, h, rfl, rfl, rfl, fun v _ => ⟨rfl, rfl⟩, fun v hv => ?_⟩
    by_contra hn
    exact absurd (hT v hv hn) (Finset.notMem_empty v)
  · intro v T0 _ ih a b h hT
    by_cases hgood : v ∈ S ∨ (‖a.2 v‖ ≤ 1 ∧ ‖b.2 v‖ ≤ 1)
    · apply ih a b h
      intro w hw hn
      rcases Finset.mem_insert.mp (hT w hw hn) with h0 | h0
      · subst h0
        rcases hgood with h1 | h1
        · exact absurd h1 hw
        · exact absurd h1 hn
      · exact h0
    have hvS : v ∉ S := fun h0 => hgood (Or.inl h0)
    have hni : 1 < ‖a.2 v‖ ∨ 1 < ‖b.2 v‖ := by
      by_contra hc
      push_neg at hc
      exact hgood (Or.inr hc)
    obtain ⟨h2v, hΔv⟩ := hS v hvS
    have hav : a.2 v * a.2 v - algebraMap D.host.F (v.adicCompletion D.host.F) Δ * (b.2 v * b.2 v) = 1 := by
      have h0 := congrArg (fun z : AF D.host.F => z.2 v) h
      simp only [finite_adele_snd_sub, finite_adele_snd_mul, finite_adele_snd_one] at h0
      rw [← finite_adele_snd_algebraMap Δ v]
      exact h0
    obtain ⟨s, hs⟩ := sq_of_nonint (F := D.host.F) (v := v)
      (Δ := algebraMap D.host.F (v.adicCompletion D.host.F) Δ) (a := a.2 v) (b := b.2 v) h2v hΔv hav hni
    obtain ⟨e, he, hee⟩ := exists_splitIdem' δ hδ hδ0 Δ hΔ v s hs
    obtain ⟨a', ha'⟩ : ∃ a' : AF D.host.F, a' = a - epv v * a + epv v := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b' : AF D.host.F, b' = b - epv v * b := ⟨_, rfl⟩
    have ha'1 : a'.1 = a.1 := by rw [ha', finite_adele_fst_add, finite_adele_fst_sub, finite_adele_fst_mul, epv_fst]; ring
    have hb'1 : b'.1 = b.1 := by rw [hb', finite_adele_fst_sub, finite_adele_fst_mul, epv_fst]; ring
    have ha'v : a'.2 v = 1 := by rw [ha', finite_adele_snd_add, finite_adele_snd_sub, finite_adele_snd_mul, epv_self]; ring
    have hb'v : b'.2 v = 0 := by rw [hb', finite_adele_snd_sub, finite_adele_snd_mul, epv_self]; ring
    have ha'w : ∀ w, w ≠ v → a'.2 w = a.2 w := by
      intro w hw
      rw [ha', finite_adele_snd_add, finite_adele_snd_sub, finite_adele_snd_mul, epv_ne hw]
      ring
    have hb'w : ∀ w, w ≠ v → b'.2 w = b.2 w := by
      intro w hw
      rw [hb', finite_adele_snd_sub, finite_adele_snd_mul, epv_ne hw]
      ring
    have h' : a' * a' - DA Δ * (b' * b') = 1 := by
      apply hAF
      · have h0 := congrArg (fun z : AF D.host.F => z.1) h
        simp only [finite_adele_fst_sub, finite_adele_fst_mul, finite_adele_fst_one] at h0 ⊢
        rw [ha'1, hb'1]
        exact h0
      · intro w
        have h0 := congrArg (fun z : AF D.host.F => z.2 w) h
        simp only [finite_adele_snd_sub, finite_adele_snd_mul, finite_adele_snd_one] at h0 ⊢
        by_cases hw : w = v
        · subst hw
          rw [ha'v, hb'v]
          ring
        · rw [ha'w w hw, hb'w w hw]
          exact h0
    have hX : (((mkU δ hδ Δ hΔ h : FirstPropositionFrame D) : (AE D)ˣ) : AE D) = pt δ a b := rfl
    have hX' : (((mkU δ hδ Δ hΔ h' : FirstPropositionFrame D) : (AE D)ˣ) : AE D) = pt δ a' b' := rfl
    have hsupp : SuppAtU D e ((mkU δ hδ Δ hΔ h' * (mkU δ hδ Δ hΔ h)⁻¹ : FirstPropositionFrame D) : (AE D)ˣ) := by
      unfold SuppAtU
      rw [hee]
      obtain ⟨u, hu⟩ : ∃ u : AE D, u = ((((mkU δ hδ Δ hΔ h)⁻¹ : FirstPropositionFrame D) : (AE D)ˣ) : AE D) := ⟨_, rfl⟩
      have hXu : pt δ a b * u = 1 := by
        rw [← hX, hu]
        simp
      have hval : ((((mkU δ hδ Δ hΔ h' * (mkU δ hδ Δ hΔ h)⁻¹ : FirstPropositionFrame D)) : (AE D)ˣ) : AE D) =
          pt δ a' b' * u := by
        rw [hu, ← hX']
        simp
      rw [hval, ← hι]
      have hk : ι (epv v) * ι (epv v) = ι (epv v) := by rw [← map_mul, epv_sq]
      have hda : a' = a + epv v * (1 - a) := by rw [ha']; ring
      have hdb : b' = b + epv v * (-b) := by rw [hb']; ring
      rw [hpt] at hXu
      rw [hpt, hda, hdb, map_add, map_add, map_mul, map_mul, map_sub, map_one, map_neg]
      linear_combination (2 * ι (epv v) - 1 - ι (epv v) * ι (epv v)) * hXu + (u - 1) * hk
    have hlam : lam (mkU δ hδ Δ hΔ h') = lam (mkU δ hδ Δ hΔ h) := by
      have h1 := hsplit e he _ hsupp
      rw [map_mul, map_inv] at h1
      exact mul_inv_eq_one.mp h1
    obtain ⟨a'', b'', h'', hl, h1a, h1b, hSab, hint⟩ := ih a' b' h' (by
      intro w hw hn
      have hwv : w ≠ v := by
        rintro rfl
        apply hn
        rw [ha'v, hb'v]
        simp
      rw [ha'w w hwv, hb'w w hwv] at hn
      rcases Finset.mem_insert.mp (hT w hw hn) with h0 | h0
      · exact absurd h0 hwv
      · exact h0)
    refine ⟨a'', b'', h'', hl.trans hlam, h1a.trans ha'1, h1b.trans hb'1, fun w hw => ?_, hint⟩
    have hwv : w ≠ v := fun h0 => hvS (h0 ▸ hw)
    obtain ⟨h1, h2⟩ := hSab w hw
    exact ⟨h1.trans (ha'w w hwv), h2.trans (hb'w w hwv)⟩
end Formalism.IndefR.Fin.U1
