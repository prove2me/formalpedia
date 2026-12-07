-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_cochain_c632aacc2aed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:27.622429+00:00
-- url     : https://prove2.me/submissions/7d3dbcbf-81fc-48e9-aff2-2b59461ddd5f

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_46.hex_46.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_deg_mul_9ecb394ad1ac
import Theorems.hex_d2.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_continuous_comp_of_isOpen_ker_733f687d7b21
import Theorems.hex_15.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_rho_eq_pow_26935f0703ca
import Theorems.hex_5c.hex_6b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_geo_620750641695
import Theorems.hex_82.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_pow_eq_one_289c731ac5fd
import Theorems.hex_d4.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_eq_zero_6047bbcf0057
import Theorems.hex_fe.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_pow_mul_eq_one__600624da65bb
import Theorems.hex_90.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_tri_add_60a04093e15e
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M₁ M₂ P : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup P] [Module R P]
variable [TopologicalSpace M₁] [DiscreteTopology M₁] [TopologicalSpace M₂] [DiscreteTopology M₂]
  [TopologicalSpace P] [DiscreteTopology P] [Finite M₁] [Finite M₂] [Finite P]
  {I : Subgroup D} {φ : D}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
theorem _root_.solution {rho₁ : Representation R D M₁} {rho₂ : Representation R D M₂}
    {rhoP : Representation R D P} (b : M₁ →ₗ[R] M₂ →ₗ[R] P)
    (hbe : ∀ g x y, b (rho₁ g x) (rho₂ g y) = rhoP g (b x y))
    {n : ℕ} (hn0 : 0 < n) (hn₁ : ∀ m : M₁, n • m = 0) (hn₂ : ∀ m : M₂, n • m = 0)
    (hnP : ∀ m : P, n • m = 0)
    (hc₁ : ContAction rho₁) (hc₂ : ContAction rho₂) (hcP : ContAction rhoP)
    (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hdeg : ∀ N : ℕ, 0 < N → ∃ d : D →* Multiplicative (ZMod N), IsOpen (d.ker : Set D) ∧
      (∀ σ ∈ I, d σ = 1) ∧ d φ = Multiplicative.ofAdd 1)
    (hI₁ : ∀ σ ∈ I, rho₁ σ = 1) (hI₂ : ∀ σ ∈ I, rho₂ σ = 1) (hIP : ∀ σ ∈ I, rhoP σ = 1)
    (z₁ : Z1 rho₁) (z₂ : Z1 rho₂) (h₁ : ∀ σ ∈ I, z₁.1 σ = 0) (h₂ : ∀ σ ∈ I, z₂.1 σ = 0) :
    ∃ c : D → P, Continuous c ∧
      ∀ g h, rhoP g (c h) - c (g * h) + c g = b (z₁.1 g) (rho₂ g (z₂.1 h)) := by
  obtain ⟨A₁, hA₁, e₁⟩ := exists_pow_eq_one rho₁ φ
  obtain ⟨A₂, hA₂, e₂⟩ := exists_pow_eq_one rho₂ φ
  obtain ⟨A₃, hA₃, e₃⟩ := exists_pow_eq_one rhoP φ
  set N₁ := A₁ * A₂ * A₃ with hN₁
  have hN₁pos : 0 < N₁ := Nat.mul_pos (Nat.mul_pos hA₁ hA₂) hA₃
  have f₁N : rho₁ φ ^ N₁ = 1 := by
    rw [hN₁, mul_assoc, pow_mul, e₁, one_pow]
  have f₂N : rho₂ φ ^ N₁ = 1 := by
    rw [hN₁, mul_comm A₁, mul_assoc, pow_mul, e₂, one_pow]
  have fPN : rhoP φ ^ N₁ = 1 := by
    rw [hN₁, mul_comm, pow_mul, e₃, one_pow]
  set N₀ := n * N₁ with hN₀
  have f₁0 : rho₁ φ ^ N₀ = 1 := pow_mul_eq_one' n f₁N
  have f₂0 : rho₂ φ ^ N₀ = 1 := pow_mul_eq_one' n f₂N
  have fP0 : rhoP φ ^ N₀ = 1 := pow_mul_eq_one' n fPN
  set N := n * N₀ with hN
  have hNpos : 0 < N := Nat.mul_pos hn0 (Nat.mul_pos hn0 hN₁pos)
  haveI : NeZero N := ⟨hNpos.ne'⟩
  have f₁F : rho₁ φ ^ N = 1 := pow_mul_eq_one' n f₁0
  have f₂F : rho₂ φ ^ N = 1 := pow_mul_eq_one' n f₂0
  have fPF : rhoP φ ^ N = 1 := pow_mul_eq_one' n fP0
  obtain ⟨d, hd, hdI, hdφ⟩ := hdeg N hNpos
  set m₁ := z₁.1 φ
  set m₂ := z₂.1 φ
  have g₁ : geo (rho₁ φ) m₁ N = 0 := geo_eq_zero _ hn₁ f₁0 _
  have g₂ : geo (rho₂ φ) m₂ N = 0 := geo_eq_zero _ hn₂ f₂0 _
  have g₂0 : geo (rho₂ φ) m₂ N₀ = 0 := geo_eq_zero _ hn₂ f₂N _
  have hb : ∀ x y, b (rho₁ φ x) (rho₂ φ y) = rhoP φ (b x y) := hbe φ
  set T := tri (rho₁ φ) (rho₂ φ) b m₁ m₂ with hT
  have hadd : ∀ a c, T (a + c) = T a + (rhoP φ ^ a) (T c) +
      b (geo (rho₁ φ) m₁ a) ((rho₂ φ ^ a) (geo (rho₂ φ) m₂ c)) :=
    tri_add (rho₁ φ) (rho₂ φ) (rhoP φ) b hb m₁ m₂
  have hmul : ∀ a, T (a * N₀) = a • T N₀ := fun a => by
    induction a with
    | zero => simp [hT, tri]
    | succ a ih =>
      rw [add_mul, one_mul, hadd, ih, g₂0, pow_mul', fP0, one_pow, Module.End.one_apply, map_zero,
        map_zero, add_zero, add_smul, one_smul]
  have hTN : T N = 0 := by
    rw [hN, hmul, hnP]
  have hper : Function.Periodic T N := fun k => by
    rw [hadd, hTN, g₂, map_zero, map_zero, map_zero, add_zero, add_zero]
  refine ⟨fun g => - T (deg d g),
    continuous_comp_of_isOpen_ker d hd (fun z => - T (Multiplicative.toAdd z).val), fun g h => ?_⟩
  have r₂ := rho_eq_pow hc₂ hgen hI₂ d hd hdI hdφ f₂F g
  have rP := rho_eq_pow hcP hgen hIP d hd hdI hdφ fPF g
  have y₁ := eq_geo hc₁ hgen hI₁ d hd hdI hdφ f₁F z₁.2 h₁ g₁ g
  have y₂ := eq_geo hc₂ hgen hI₂ d hd hdI hdφ f₂F z₂.2 h₂ g₂ h
  simp only []
  rw [deg_mul, hper.map_mod_nat, hadd, y₁, y₂, r₂, rP, map_neg]
  abel
end GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
