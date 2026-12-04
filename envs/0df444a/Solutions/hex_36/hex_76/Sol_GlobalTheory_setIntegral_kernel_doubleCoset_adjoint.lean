-- Prove2me | solution 1 for GlobalTheory.setIntegral_kernel_doubleCoset_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:54:10.945725+00:00
-- url     : https://prove2.me/submissions/13412a45-db97-439e-b30f-f121830a7d95

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Theorems.hex_d2.hex_5b.Thm_GlobalTheory_setIntegral_fundamentalDomain_mul_right
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_integrableOn_fundamentalDomain_mul_right
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MeasureTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {G H : Type} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (Γ K : Subgroup H) [Countable Γ] (𝓕 : Set H) (x : H) (A A' : Finset H) (Kn : G → H → ℂ) (F : H → ℂ) (n : ℕ) (c : ℕ → ℂ) (B : ℕ → Finset G), IsFundamentalDomain Γ 𝓕 μ → (∀ a ∈ A, ∃ k₁ ∈ K, ∃ k₂ ∈ K, a = k₁ * x * k₂) → (∀ a ∈ A', ∃ k₁ ∈ K, ∃ k₂ ∈ K, a = k₁ * x⁻¹ * k₂) → A.card = A'.card → (∀ γ ∈ Γ, ∀ h, F (γ * h) = F h) → (∀ k ∈ K, ∀ h, F (h * k) = F h) → (∀ g, ∀ γ ∈ Γ, ∀ h, Kn g (γ * h) = Kn g h) → (∀ g, ∀ k ∈ K, ∀ h, Kn g (h * k) = Kn g h) → (∀ g y, IntegrableOn (fun h => Kn g h * F (h * y)) 𝓕 μ) → (∀ g h, ∑ a ∈ A', Kn g (h * a) = ∑ j ∈ Finset.range n, c j * ∑ b ∈ B j, Kn (g * b) h) → ∀ g, ∫ h in 𝓕, Kn g h * ∑ a ∈ A, F (h * a) ∂μ = ∑ j ∈ Finset.range n, c j * ∑ b ∈ B j, ∫ h in 𝓕, Kn (g * b) h * F h ∂μ := by
  intro G H _ _ _ _ _ _ μ _ _ Γ K _ 𝓕 x A A' Kn F n c B h𝓕 hA hA' hcard hFl hFr hKl hKr hint hker g
  have hu : ∀ γ ∈ Γ, ∀ h, (fun h => Kn g h * F (h * x)) (γ * h) = (fun h => Kn g h * F (h * x)) h := by
    intro γ hγ h
    simp only [hKl g γ hγ, mul_assoc, hFl γ hγ]
  have h1 : ∀ a ∈ A, ∫ h in 𝓕, Kn g h * F (h * a) ∂μ = ∫ h in 𝓕, Kn g h * F (h * x) ∂μ := by
    intro a ha
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hA a ha
    refine Eq.trans ?_ (setIntegral_fundamentalDomain_mul_right h𝓕 k₁ (fun h => Kn g h * F (h * x)) hu)
    congr 1
    funext h
    rw [hKr g k₁ hk₁, ← mul_assoc, hFr k₂ hk₂, ← mul_assoc]
  have h2e : ∀ a ∈ A', ∃ y, (fun h => Kn g (h * a) * F h)
      = fun h => (fun h => Kn g h * F (h * x)) (h * y) := by
    intro a ha
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hA' a ha
    refine ⟨k₁ * x⁻¹, funext fun h => ?_⟩
    have : h * (k₁ * x⁻¹) * x = h * k₁ := by group
    simp only [this]
    rw [hFr k₁ hk₁, ← mul_assoc, hKr g k₂ hk₂]
  have h2 : ∀ a ∈ A', ∫ h in 𝓕, Kn g (h * a) * F h ∂μ = ∫ h in 𝓕, Kn g h * F (h * x) ∂μ := by
    intro a ha
    obtain ⟨y, hy⟩ := h2e a ha
    rw [hy]
    exact setIntegral_fundamentalDomain_mul_right h𝓕 y (fun h => Kn g h * F (h * x)) hu
  have h2i : ∀ a ∈ A', IntegrableOn (fun h => Kn g (h * a) * F h) 𝓕 μ := by
    intro a ha
    obtain ⟨y, hy⟩ := h2e a ha
    rw [hy]
    exact integrableOn_fundamentalDomain_mul_right h𝓕 y (fun h => Kn g h * F (h * x)) hu (hint g x)
  have hi1 : ∀ g, IntegrableOn (fun h => Kn g h * F h) 𝓕 μ := fun g => by
    simpa using hint g 1
  calc ∫ h in 𝓕, Kn g h * ∑ a ∈ A, F (h * a) ∂μ
      = ∑ a ∈ A, ∫ h in 𝓕, Kn g h * F (h * a) ∂μ := by
        simp_rw [Finset.mul_sum]
        exact integral_finset_sum _ fun a _ => hint g a
    _ = ∑ a ∈ A', ∫ h in 𝓕, Kn g (h * a) * F h ∂μ := by
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
          hcard]
    _ = ∫ h in 𝓕, ∑ a ∈ A', Kn g (h * a) * F h ∂μ := (integral_finset_sum _ h2i).symm
    _ = ∫ h in 𝓕, ∑ j ∈ Finset.range n, c j * ∑ b ∈ B j, Kn (g * b) h * F h ∂μ := by
        congr 1
        funext h
        rw [← Finset.sum_mul, hker, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = _ := by
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul, integral_finset_sum _ fun b _ => hi1 (g * b)]
        · intro j _
          exact (integrable_finset_sum _ fun b _ => hi1 (g * b)).const_mul _
end GlobalTheory
