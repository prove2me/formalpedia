-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.IsoOpen.isoPlane_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:28:41.479575+00:00
-- url     : https://prove2.me/submissions/8486317f-098f-489c-8085-5cfbaef30b24

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
import Theorems.hex_ef.hex_fd.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_form_conj
import Theorems.hex_e2.hex_c8.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_exists_diag
import Theorems.hex_14.hex_dd.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_plane_of
import Theorems.hex_a4.hex_d5.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sigR_twice
import Theorems.hex_da.hex_4b.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sigR_iota
import Theorems.hex_e0.hex_a6.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sigR_JR
import Theorems.hex_0b.hex_6b.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_exists_lam
import Theorems.hex_b5.hex_ae.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_fixed_eq
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_sig_twice
import Theorems.hex_b8.hex_02.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_trace_mem
import Theorems.hex_ac.hex_8a.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_eventually_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
namespace GlobalTheory.CompanionTheory.SaGen.IsoOpen
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ {K : Type} [NontriviallyNormedField K] [ProperSpace K] [Algebra F K], IsoAt K σ J →
    ∃ a₀ b₀ : Fin M → K ⊗[F] E, ∀ᶠ p in nhds (a₀, b₀), IsoPlane K σ J p.1 p.2 := by
  intro F E _ _ _ _ _ σ hcm M J hJ K _ _ _ hiso
  obtain ⟨u, v, huu, huv⟩ := hiso
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (K ⊗[F] E) := IsModuleTopology.isTopologicalRing K (K ⊗[F] E)
  have hs : Continuous (sigR K σ) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.TensorProduct.map (AlgHom.id K K) σ).toLinearMap
  have hc : ∀ t, sigR K σ (sigR K σ t) = t := sigR_twice σ (sig_twice hcm) K
  have hJ' : ∀ i j, sigR K σ (JR K J j i) = JR K J i j := sigR_JR σ hJ.1 K
  obtain ⟨lam, hlam⟩ := exists_lam (F := F) (E := E) K
  have hlamC : Continuous lam := IsModuleTopology.continuous_of_linearMap lam
  have hfix : ∀ x, sigR K σ x = x → x = algebraMap K (K ⊗[F] E) (lam x) := by
    intro x hx
    obtain ⟨t, rfl⟩ := fixed_eq σ (trace_mem hcm) K h2K hx
    rw [hlam]
  have h3 : algebraMap K (K ⊗[F] E) 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap K (K ⊗[F] E)) 2, ← map_mul, inv_mul_cancel₀ h2K, map_one]
  obtain ⟨a₀, b₀, haa, hbb, hab, -⟩ :=
    exists_diag hc hJ' (algebraMap K (K ⊗[F] E) 2⁻¹) h3 (sigR_iota σ K _) u v huu huv
  have haa' : hR K σ J a₀ a₀ = 2 := haa
  have hbb' : hR K σ J b₀ b₀ = -2 := hbb
  have hab' : hR K σ J a₀ b₀ = 0 := hab
  have hconj : ∀ x y, sigR K σ (hR K σ J x y) = hR K σ J y x := fun x y => form_conj hc hJ' x y
  refine ⟨a₀, b₀, ?_⟩
  have hh : ∀ {f g : (Fin M → K ⊗[F] E) × (Fin M → K ⊗[F] E) → Fin M → K ⊗[F] E},
      Continuous f → Continuous g → Continuous fun p => hR K σ J (f p) (g p) := by
    intro f g hf hg
    unfold hR Formalism.UG.hform
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact ((hs.comp ((continuous_apply i).comp hf)).mul continuous_const).mul ((continuous_apply j).comp hg)
  have hev := eventually_sq h2K
    (fun p : (Fin M → K ⊗[F] E) × (Fin M → K ⊗[F] E) => lam (hR K σ J p.1 p.1))
    (fun p => lam (hR K σ J p.2 p.2)) (fun p => lam (hR K σ J p.1 p.2 * hR K σ J p.2 p.1)) (a₀, b₀)
    (hlamC.comp (hh continuous_fst continuous_fst)) (hlamC.comp (hh continuous_snd continuous_snd))
    (hlamC.comp ((hh continuous_fst continuous_snd).mul (hh continuous_snd continuous_fst)))
    (by
      change lam (hR K σ J a₀ a₀) = 2
      rw [haa', ← map_ofNat (algebraMap K (K ⊗[F] E)) 2, hlam])
    (by
      change lam (hR K σ J b₀ b₀) = -2
      rw [hbb', ← map_ofNat (algebraMap K (K ⊗[F] E)) 2, ← map_neg, hlam])
    (by
      change lam (hR K σ J a₀ b₀ * hR K σ J b₀ a₀) = 0
      rw [hab', zero_mul, map_zero])
  filter_upwards [hev] with p hp
  obtain ⟨hs0, hD0, t, ht⟩ := hp
  obtain ⟨a, b⟩ := p
  simp only at hs0 hD0 ht ⊢
  have hA := hfix _ (hconj a a)
  have hC := hfix _ (hconj b b)
  have hBB := hfix (hR K σ J a b * hR K σ J b a) (by rw [map_mul, hconj, hconj, mul_comm])
  set s := lam (hR K σ J a a)
  set g := lam (hR K σ J b b)
  set n := lam (hR K σ J a b * hR K σ J b a)
  have hDι : hR K σ J a a * hR K σ J b b - hR K σ J a b * hR K σ J b a =
      algebraMap K (K ⊗[F] E) (s * g - n) := by
    rw [map_sub, map_mul, ← hA, ← hC, ← hBB]
  refine ⟨?_, ?_⟩
  · rw [hDι]
    intro h0
    have h1 := hlam (s * g - n)
    rw [h0, map_zero] at h1
    exact hD0 h1.symm
  · refine plane_of hc hJ' a b (algebraMap K (K ⊗[F] E) t) (algebraMap K (K ⊗[F] E) s⁻¹) (sigR_iota σ K _)
      (sigR_iota σ K _) ?_ ?_
    · change algebraMap K (K ⊗[F] E) s⁻¹ * hR K σ J a a = 1
      rw [hA, ← map_mul, inv_mul_cancel₀ hs0, map_one]
    · change algebraMap K (K ⊗[F] E) t * algebraMap K (K ⊗[F] E) t *
        (hR K σ J a a * hR K σ J b b - hR K σ J a b * hR K σ J b a) = -(hR K σ J a a * hR K σ J a a)
      rw [hDι, hA]
      have h4 := congrArg (algebraMap K (K ⊗[F] E)) ht
      simpa only [map_mul, map_neg] using h4
end GlobalTheory.CompanionTheory.SaGen.IsoOpen
