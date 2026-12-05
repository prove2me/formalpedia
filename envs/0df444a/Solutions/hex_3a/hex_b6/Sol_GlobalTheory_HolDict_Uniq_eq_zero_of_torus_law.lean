-- Prove2me | solution 1 for GlobalTheory.HolDict.Uniq.eq_zero_of_torus_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:09.049821+00:00
-- url     : https://prove2.me/submissions/12e9825a-ba23-460c-b40a-c82a6b3ee66c

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
import Theorems.hex_4b.hex_87.Thm_GlobalTheory_HolDict_Uniq_of_oneE
import Theorems.hex_a9.hex_f4.Thm_GlobalTheory_HolDict_Uniq_local_zero
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d7.hex_d5.Thm_GlobalTheory_HolDict_GS_smooth_gramSchmidt
import Theorems.hex_1a.hex_35.Thm_GlobalTheory_HolDict_TorusLaw_mul_torEl_mem
import Theorems.hex_8b.hex_1c.Thm_GlobalTheory_HolDict_TorusLaw_units_of_orth
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_HolDict_frDoms_open_preconnected_stable
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_96.hex_93.Thm_GlobalTheory_SCV_eqOn_of_eventuallyEq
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Uniq
open Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]
namespace GlobalTheory.HolDict.Uniq
theorem _root_.solution (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Hm : ι → Mt n) (q : ι → ℕ) (x₀ : ι → Mt n)
    (w : ι → Fin n → ℤ) (h : ∀ τ, OrthFr (Hm τ) (q τ) (x₀ τ)) (f : (ι → Mt n) → ℂ) (hf : HolFn Hm q x₀ w f)
    (ht : ∀ u ∈ UG Hm, ∀ s, f (torEl x₀ s * u) = torCh w s * f u) (h1 : f 1 = 0) : ∀ u ∈ UG Hm, f u = 0 := by
  obtain ⟨P, ⟨hPd, hPw⟩, hPf⟩ := hf
  obtain ⟨hFo, hFc, hFs, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable n ι Hm q x₀ h
  have hx0u : ∀ τ, IsUnit (x₀ τ).det := fun τ => (TorusLaw.units_of_orth (h τ)).1
  have hinv : ∀ τ, (x₀ τ)⁻¹ * x₀ τ = 1 := fun τ => Matrix.nonsing_inv_mul (x₀ τ) (hx0u τ)
  have hinv' : ∀ τ, x₀ τ * (x₀ τ)⁻¹ = 1 := fun τ => Matrix.mul_nonsing_inv (x₀ τ) (hx0u τ)
  have hUpT1 : UpT (1 : Mt n) := ⟨by simp, fun a c hac => Matrix.one_apply_ne (ne_of_lt hac).symm⟩
  have hUHmul : ∀ (H g k : Mt n), g ∈ Formalism.QuantumDeterminants.UH H → k ∈ Formalism.QuantumDeterminants.UH H → g * k ∈ Formalism.QuantumDeterminants.UH H := by
    intro H g k hg hk
    simp only [Formalism.QuantumDeterminants.UH, Set.mem_setOf_eq] at hg hk ⊢
    rw [Matrix.conjTranspose_mul]
    calc kᴴ * gᴴ * H * (g * k) = kᴴ * (gᴴ * H * g) * k := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hg, hk]
  have hUG1 : (1 : ι → Mt n) ∈ UG Hm := by
    simp only [UG, Set.mem_setOf_eq]; intro τ; simp [Formalism.QuantumDeterminants.UH]
  have hUGmul : ∀ u v : ι → Mt n, u ∈ UG Hm → v ∈ UG Hm → u * v ∈ UG Hm := by
    intro u v hu hv
    simp only [UG, Set.mem_setOf_eq] at hu hv ⊢
    intro τ; exact hUHmul _ _ _ (hu τ) (hv τ)
  have htor : ∀ s, torEl x₀ s ∈ UG Hm := fun s => by
    have := TorusLaw.mul_torEl_mem h s hUG1
    rwa [one_mul] at this

  have hPt : ∀ x ∈ frDoms Hm q, ∀ s,
      P (fun τ => (torEl x₀ s τ * Matrix.of (x τ) : Mt n)) = torCh w s * P x := by
    intro x hx s
    choose β _ hβ using fun τ => GlobalTheory.HolDict.GS.smooth_gramSchmidt n (Hm τ) (q τ) (x₀ τ) (h τ)
    have hxτ : ∀ τ, Matrix.of (x τ) ∈ frDom (Hm τ) (q τ) := hx
    obtain ⟨b, hb⟩ : ∃ b : ι → Mt n, ∀ τ, b τ = Matrix.of (β τ (x τ)) := ⟨_, fun _ => rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : ι → Mt n, ∀ τ, u τ = Matrix.of (x τ) * (b τ)⁻¹ * (x₀ τ)⁻¹ :=
      ⟨_, fun _ => rfl⟩
    have hbT : ∀ τ, UpT (b τ) := fun τ => by rw [hb]; exact (hβ τ (x τ) (hxτ τ)).1
    have huG : u ∈ UG Hm := by
      simp only [UG, Set.mem_setOf_eq]; intro τ; rw [hu, hb]; exact (hβ τ (x τ) (hxτ τ)).2
    have hxeq : ∀ τ, (Matrix.of (x τ) : Mt n) = u τ * x₀ τ * b τ := by
      intro τ
      have hbu : IsUnit (b τ).det := isUnit_iff_ne_zero.2 (hbT τ).1
      have e2 : (b τ)⁻¹ * b τ = 1 := Matrix.nonsing_inv_mul (b τ) hbu
      rw [hu]
      calc (Matrix.of (x τ) : Mt n) = Matrix.of (x τ) * ((b τ)⁻¹ * ((x₀ τ)⁻¹ * x₀ τ) * b τ) := by
            rw [hinv τ, Matrix.mul_one, e2, Matrix.mul_one]
        _ = Matrix.of (x τ) * (b τ)⁻¹ * (x₀ τ)⁻¹ * x₀ τ * b τ := by simp only [Matrix.mul_assoc]
    have hF1 : ∀ v ∈ UG Hm, (fun τ => (v τ * x₀ τ : Mt n)) ∈ frDoms Hm q := by
      intro v hv
      have := hFs v hv (fun _ => 1) (fun _ => hUpT1) (fun τ => (x₀ τ : Mt n)) hx0
      simp only [Matrix.mul_one] at this
      exact this
    have e1 : P x = (∏ τ, ∏ a, b τ a a ^ w τ a) * f u := by
      calc P x = P (fun τ => (Matrix.of ((fun τ => (u τ * x₀ τ : Mt n)) τ) * b τ : Mt n)) := by
            congr 1; funext τ; exact hxeq τ
        _ = (∏ τ, ∏ a, b τ a a ^ w τ a) * P (fun τ => (u τ * x₀ τ : Mt n)) := hPw _ (hF1 u huG) b hbT
        _ = (∏ τ, ∏ a, b τ a a ^ w τ a) * f u := by rw [hPf u huG]
    have hv : torEl x₀ s * u ∈ UG Hm := hUGmul _ _ (htor s) huG
    have e2 : P (fun τ => (torEl x₀ s τ * Matrix.of (x τ) : Mt n)) =
        (∏ τ, ∏ a, b τ a a ^ w τ a) * f (torEl x₀ s * u) := by
      calc P (fun τ => (torEl x₀ s τ * Matrix.of (x τ) : Mt n))
          = P (fun τ => (Matrix.of ((fun τ => ((torEl x₀ s * u) τ * x₀ τ : Mt n)) τ) * b τ : Mt n)) := by
            congr 1; funext τ
            show torEl x₀ s τ * Matrix.of (x τ) = torEl x₀ s τ * u τ * x₀ τ * b τ
            rw [hxeq τ]; simp only [Matrix.mul_assoc]
        _ = (∏ τ, ∏ a, b τ a a ^ w τ a) * P (fun τ => ((torEl x₀ s * u) τ * x₀ τ : Mt n)) :=
            hPw _ (hF1 _ hv) b hbT
        _ = (∏ τ, ∏ a, b τ a a ^ w τ a) * f (torEl x₀ s * u) := by rw [hPf _ hv]
    rw [e2, ht u huG s, e1]; ring

  obtain ⟨m, hm⟩ : ∃ m : (ι → Fin n → Fin n → ℂ) → (ι → Fin n → Fin n → ℂ),
      ∀ y, m y = fun τ => (x₀ τ * Matrix.of (y τ) : Mt n) := ⟨_, fun _ => rfl⟩
  have hmd : Differentiable ℂ m := by
    rw [show m = fun y τ => (x₀ τ * Matrix.of (y τ) : Mt n) from funext hm]
    refine differentiable_pi.2 fun τ => differentiable_pi.2 fun a => differentiable_pi.2 fun c => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    first
    | fun_prop
    | exact Differentiable.sum fun j _ => (differentiable_const _).mul (by fun_prop)
  have hm1 : m (oneE ι n) = fun τ => (x₀ τ : Mt n) := by
    rw [hm]; funext τ
    show x₀ τ * Matrix.of (oneE ι n τ) = x₀ τ
    rw [of_oneE, Matrix.mul_one]
  have hΩ : m ⁻¹' frDoms Hm q ∈ 𝓝 (oneE ι n) :=
    (hmd.continuous.isOpen_preimage _ hFo).mem_nhds (by show m (oneE ι n) ∈ frDoms Hm q; rw [hm1]; exact hx0)
  have hQd : DifferentiableOn ℂ (fun y => P (m y)) (m ⁻¹' frDoms Hm q) :=
    hPd.comp hmd.differentiableOn (fun _ hy => hy)
  have hb' : ∀ y ∈ m ⁻¹' frDoms Hm q, ∀ b : ι → Mt n, (∀ τ, UpT (b τ)) → P (m y) = 0 →
      P (m (fun τ => (Matrix.of (y τ) * b τ : Mt n))) = 0 := by
    intro y hy b hbT h0
    have e : m (fun τ => (Matrix.of (y τ) * b τ : Mt n)) =
        fun τ => (Matrix.of (m y τ) * b τ : Mt n) := by
      refine (hm _).trans ?_
      funext τ
      rw [hm y]
      show x₀ τ * (Matrix.of (y τ) * b τ) = x₀ τ * Matrix.of (y τ) * b τ
      rw [Matrix.mul_assoc]
    rw [e, hPw _ hy b hbT, h0, mul_zero]
  have hd' : ∀ y ∈ m ⁻¹' frDoms Hm q, ∀ y' ∈ m ⁻¹' frDoms Hm q, ∀ s : ι → Fin n → ℝ,
      (∀ τ, Matrix.of (y' τ) * diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) =
        diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) * Matrix.of (y τ)) →
      P (m y') = P (m y) := by
    intro y hy y' hy' s hcomm
    obtain ⟨E, hE⟩ : ∃ E : ι → Mt n, ∀ τ, E τ = diagonal (fun a => Complex.exp (-(s τ a : ℂ) * Complex.I)) :=
      ⟨_, fun _ => rfl⟩
    have hET : ∀ τ, UpT (E τ) := by
      intro τ
      refine ⟨?_, fun a c hac => ?_⟩
      · rw [hE, Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun a _ => Complex.exp_ne_zero _
      · rw [hE]; exact Matrix.diagonal_apply_ne _ (ne_of_lt hac).symm
    have hDE : ∀ τ, diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) * E τ = 1 := by
      intro τ
      rw [hE, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext a
      rw [← Complex.exp_add]; simp
    have htx : ∀ τ, torEl x₀ s τ * x₀ τ =
        x₀ τ * diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) := by
      intro τ
      simp only [torEl, Matrix.mul_assoc, hinv τ, Matrix.mul_one]
    have e : m y' = fun τ => (Matrix.of ((fun τ => (torEl x₀ s τ * Matrix.of (m y τ) : Mt n)) τ) * E τ : Mt n) := by
      simp only [hm]; funext τ
      show x₀ τ * Matrix.of (y' τ) = torEl x₀ s τ * (x₀ τ * Matrix.of (y τ)) * E τ
      rw [← Matrix.mul_assoc (torEl x₀ s τ), htx τ, Matrix.mul_assoc (x₀ τ), ← hcomm τ,
        Matrix.mul_assoc, Matrix.mul_assoc, hDE τ, Matrix.mul_one]
    have hT : (fun τ => (torEl x₀ s τ * Matrix.of (m y τ) : Mt n)) ∈ frDoms Hm q := by
      have := hFs (torEl x₀ s) (htor s) (fun _ => 1) (fun _ => hUpT1) (m y) hy
      simp only [Matrix.mul_one] at this
      exact this
    have hc : (∏ τ, ∏ a, E τ a a ^ w τ a) * torCh w s = 1 := by
      simp only [hE, torCh, Matrix.diagonal_apply_eq, ← Finset.prod_mul_distrib, ← mul_zpow,
        ← Complex.exp_add]
      simp
    rw [e, hPw _ hT E hET, hPt _ hy s, ← mul_assoc, hc, one_mul]
  have h1' : P (m (oneE ι n)) = 0 := by
    rw [hm1]
    have := hPf 1 hUG1
    rw [h1] at this
    simpa using this.symm
  have hloc := local_zero (Q := fun y => P (m y)) hΩ hQd hb' hd' h1'

  obtain ⟨m', hm'⟩ : ∃ m' : (ι → Fin n → Fin n → ℂ) → (ι → Fin n → Fin n → ℂ),
      ∀ y, m' y = fun τ => ((x₀ τ)⁻¹ * Matrix.of (y τ) : Mt n) := ⟨_, fun _ => rfl⟩
  have hmm' : ∀ y, m (m' y) = y := by
    intro y; rw [hm, hm']; funext τ
    show x₀ τ * ((x₀ τ)⁻¹ * Matrix.of (y τ)) = Matrix.of (y τ)
    rw [← Matrix.mul_assoc, hinv' τ, Matrix.one_mul]
  have hm'0 : m' (fun τ => (x₀ τ : Mt n)) = oneE ι n := by
    refine (hm' _).trans ?_
    funext τ
    show (x₀ τ)⁻¹ * x₀ τ = Matrix.of (oneE ι n τ)
    rw [of_oneE, hinv τ]
  have hm'c : Continuous m' := by
    rw [show m' = fun y τ => ((x₀ τ)⁻¹ * Matrix.of (y τ) : Mt n) from funext hm']
    refine continuous_pi fun τ => continuous_pi fun a => continuous_pi fun c => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    first
    | fun_prop
    | exact continuous_finset_sum _ fun j _ => continuous_const.mul (by fun_prop)
  have hPloc : P =ᶠ[𝓝 (fun τ => (x₀ τ : Mt n))] 0 := by
    have ht' : Tendsto m' (𝓝 (fun τ => (x₀ τ : Mt n))) (𝓝 (oneE ι n)) := by
      rw [← hm'0]; exact hm'c.continuousAt
    filter_upwards [hloc.comp_tendsto ht'] with y hy
    have hy' : P (m (m' y)) = 0 := by simpa [Function.comp] using hy
    rw [hmm' y] at hy'
    exact hy'
  have hEq := GlobalTheory.SCV.eqOn_of_eventuallyEq hFo hFc hPd
    (differentiableOn_const (0 : ℂ) : DifferentiableOn ℂ (0 : (ι → Fin n → Fin n → ℂ) → ℂ) _) hx0 hPloc
  intro u hu
  rw [hPf u hu]
  have hux : (fun τ => (u τ * x₀ τ : Mt n)) ∈ frDoms Hm q := by
    have := hFs u hu (fun _ => 1) (fun _ => hUpT1) (fun τ => (x₀ τ : Mt n)) hx0
    simp only [Matrix.mul_one] at this
    exact this
  exact hEq hux
end GlobalTheory.HolDict.Uniq
