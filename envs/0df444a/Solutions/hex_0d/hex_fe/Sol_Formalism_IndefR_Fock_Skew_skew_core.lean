-- Prove2me | solution 1 for Formalism.IndefR.Fock.Skew.skew_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:52:20.109022+00:00
-- url     : https://prove2.me/submissions/6007da8c-e8be-4e07-975d-2fb47dd81247

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Theorems.hex_24.hex_7b.Thm_Formalism_IndefR_Fock_Skew_prod_inv
import Theorems.hex_2b.hex_db.Thm_Formalism_IndefR_Fock_Skew_bdd_of_inv
import Theorems.hex_f5.hex_e5.Thm_Formalism_IndefR_Fock_Skew_integral_translate
import Theorems.hex_0e.hex_7f.Thm_Formalism_IndefR_Fock_Skew_heis_mul_conj
import Theorems.hex_a8.hex_ad.Thm_Formalism_IndefR_Fock_Skew_heisO_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Skew
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fock.Skew
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hstd : IsStdChar D ψ (-1)) {S T : HSp D} (μ : Measure (WO S T))
    (𝓕 : Set (WO S T)) [μ.IsAddHaarMeasure] (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) (h1 : μ 𝓕 = 1)
    (L : ℝ →+ WO S T) (f g df dg : WO S T → ℂ) (hf : IsThetaFunO ψ S T f) (hg : IsThetaFunO ψ S T g)
    (hdf : IsThetaFunO ψ S T df) (hdg : IsThetaFunO ψ S T dg)
    (hderf : ∀ x, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) f x) (df x) 0)
    (hderg : ∀ x, HasDerivAt (fun t : ℝ => heisO ψ S T (L t) g x) (dg x) 0) :
    ∫ w in 𝓕, df w * starRingEnd ℂ (g w) ∂μ = -∫ w in 𝓕, f w * starRingEnd ℂ (dg w) ∂μ := by
  obtain ⟨G, hG⟩ : ∃ G : WO S T → ℂ, G = fun w => f w * starRingEnd ℂ (g w) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : WO S T → ℂ, H = fun w => df w * starRingEnd ℂ (g w) + f w * starRingEnd ℂ (dg w) :=
    ⟨_, rfl⟩
  have hcc : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  have hGc : Continuous G := by rw [hG]; exact hf.cont.mul (hcc.comp hg.cont)
  have hH1c : Continuous fun w => df w * starRingEnd ℂ (g w) := hdf.cont.mul (hcc.comp hg.cont)
  have hH2c : Continuous fun w => f w * starRingEnd ℂ (dg w) := hf.cont.mul (hcc.comp hdg.cont)
  have hHc : Continuous H := by rw [hH]; exact hH1c.add hH2c
  have hGi : ∀ (γ : ratL T S) w, G (γ +ᵥ w) = G w := by rw [hG]; exact prod_inv hstd hf hg
  have hH1i : ∀ (γ : ratL T S) w, df (γ +ᵥ w) * starRingEnd ℂ (g (γ +ᵥ w)) = df w * starRingEnd ℂ (g w) :=
    prod_inv hstd hdf hg
  have hH2i : ∀ (γ : ratL T S) w, f (γ +ᵥ w) * starRingEnd ℂ (dg (γ +ᵥ w)) = f w * starRingEnd ℂ (dg w) :=
    prod_inv hstd hf hdg
  have hHi : ∀ (γ : ratL T S) w, H (γ +ᵥ w) = H w := fun γ w => by
    rw [hH]; simp only; rw [hH1i, hH2i]
  obtain ⟨CG, hCG⟩ := bdd_of_inv G hGc hGi
  obtain ⟨CH, hCH⟩ := bdd_of_inv H hHc hHi
  obtain ⟨C1, hC1⟩ := bdd_of_inv _ hH1c hH1i
  obtain ⟨C2, hC2⟩ := bdd_of_inv _ hH2c hH2i

  have hd0 : ∀ w, HasDerivAt (fun t : ℝ => G (w + L t)) (H w) 0 := by
    intro w
    have hp : HasDerivAt (fun t : ℝ => heisO ψ S T (L t) f w * star (heisO ψ S T (L t) g w))
        (df w * star (heisO ψ S T (L 0) g w) + heisO ψ S T (L 0) f w * star (dg w)) 0 :=
      (hderf w).mul (hderg w).star
    have e1 : (fun t : ℝ => heisO ψ S T (L t) f w * star (heisO ψ S T (L t) g w)) = fun t => G (w + L t) := by
      funext t
      rw [← starRingEnd_apply, heis_mul_conj hstd, hG]
    have e2 : df w * star (heisO ψ S T (L 0) g w) + heisO ψ S T (L 0) f w * star (dg w) = H w := by
      rw [map_zero, heisO_zero, heisO_zero, hH, ← starRingEnd_apply, ← starRingEnd_apply]
    rw [e1, e2] at hp
    exact hp
  have hdt : ∀ w (t : ℝ), HasDerivAt (fun s : ℝ => G (w + L s)) (H (w + L t)) t := by
    intro w t
    have h0 : HasDerivAt (fun s : ℝ => G (w + L t + L s)) (H (w + L t)) (t - t) := by
      rw [sub_self]; exact hd0 (w + L t)
    have h2 := h0.comp_sub_const t t
    have e : (fun s : ℝ => G (w + L s)) = fun s => G (w + L t + L (s - t)) := by
      funext s
      rw [add_assoc, ← map_add, add_sub_cancel]
    rw [e]
    exact h2

  have hfin : IsFiniteMeasure (μ.restrict 𝓕) := isFiniteMeasure_restrict.2 (by rw [h1]; simp)
  have hint : ∀ (F : WO S T → ℂ) (C : ℝ), Continuous F → (∀ x, ‖F x‖ ≤ C) → Integrable F (μ.restrict 𝓕) :=
    fun F C hc hb => Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hb)
  have hsh : ∀ t : ℝ, Continuous fun w : WO S T => w + L t := fun t => continuous_id.add continuous_const

  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict 𝓕) (x₀ := (0 : ℝ))
    (F := fun (t : ℝ) w => G (w + L t)) (F' := fun (t : ℝ) w => H (w + L t)) (bound := fun _ => CH)
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hGc.comp (hsh t)).aestronglyMeasurable)
    (hint _ CG (hGc.comp (hsh 0)) fun x => hCG _)
    ((hHc.comp (hsh 0)).aestronglyMeasurable)
    (ae_of_all _ fun w t _ => hCH _) (integrable_const CH)
    (ae_of_all _ fun w t _ => hdt w t)
  have hconst : (fun t : ℝ => ∫ w in 𝓕, G (w + L t) ∂μ) = fun _ => ∫ w in 𝓕, G w ∂μ := by
    funext t
    rw [← integral_translate μ 𝓕 h𝓕 G hGi (L t)]
    congr 1
    funext w
    rw [add_comm]
  have hzero : ∫ w in 𝓕, H (w + L 0) ∂μ = 0 := by
    have h := hmain.2
    rw [hconst] at h
    exact h.unique (hasDerivAt_const _ _)
  rw [map_zero] at hzero
  simp only [add_zero] at hzero
  rw [hH] at hzero
  rw [integral_add (hint _ C1 hH1c hC1) (hint _ C2 hH2c hC2)] at hzero
  exact eq_neg_of_add_eq_zero_left hzero
end Formalism.IndefR.Fock.Skew
