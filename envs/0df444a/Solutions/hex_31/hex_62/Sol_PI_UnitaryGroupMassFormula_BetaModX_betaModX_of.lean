-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.betaModX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:34:44.004174+00:00
-- url     : https://prove2.me/submissions/0dd23adb-6abb-4e6b-b030-889b81c08a6a

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Theorems.hex_c2.hex_6a.Thm_PI_UnitaryGroupMassFormula_BetaModX_xa_r
import Theorems.hex_2f.hex_93.Thm_PI_UnitaryGroupMassFormula_BetaModX_aut_inv
import Theorems.hex_e9.hex_bd.Thm_PI_UnitaryGroupMassFormula_BetaModX_aut_mul
import Theorems.hex_98.hex_22.Thm_PI_UnitaryGroupMassFormula_BetaModX_gS_ge_three
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution (h1 : IotaSurj) (h2 : XLamSub) (h3 : PosW) (h4 : ModXAbs)
    (D : D7) (u u' : D.what₂.Word) : PI.ScalPairs.BetaL D u u' := by
  intro hg F0 Λ hΛ x y _ _ β₁ β₂ hP1 hP2 v hv
  set γ : (VS D).V ≃ₗ[D.host.E] (VS D).V := β₂⁻¹ * β₁ with hγ
  have hγv : ∀ w, γ w = β₂.symm (β₁ w) := fun w => rfl
  have hA : IsAutLam (VS D) Λ γ := aut_mul (aut_inv hP2.1) hP1.1
  have hX1 : (Xsp x.1).map (β₁ : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp y.1 := by
    have := hP1.2.1 D.R.rS
    simpa [Xflag, Xsp, xa_r] using this
  have hX2 : (Xsp x.1).map (β₂ : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp y.1 := by
    have := hP2.2.1 D.R.rS
    simpa [Xflag, Xsp, xa_r] using this
  have hmem2 : ∀ w, β₂ w ∈ Xsp y.1 ↔ w ∈ Xsp x.1 := by
    intro w
    rw [← hX2]
    constructor
    · rintro ⟨w', hw', hww⟩
      have : w' = w := β₂.injective hww
      rw [← this]; exact hw'
    · intro hw; exact ⟨w, hw, rfl⟩
  have hmem1 : ∀ w, β₁ w ∈ Xsp y.1 ↔ w ∈ Xsp x.1 := by
    intro w
    rw [← hX1]
    constructor
    · rintro ⟨w', hw', hww⟩
      have : w' = w := β₁.injective hww
      rw [← this]; exact hw'
    · intro hw; exact ⟨w, hw, rfl⟩
  have hXγ : (Xsp x.1).map (γ : (VS D).V →ₗ[D.host.E] (VS D).V) = Xsp x.1 := by
    ext w
    constructor
    · rintro ⟨w', hw', rfl⟩
      rw [← hmem2]
      show β₂ (β₂.symm (β₁ w')) ∈ Xsp y.1
      rw [LinearEquiv.apply_symm_apply]
      exact (hmem1 w').2 hw'
    · intro hw
      refine ⟨β₁.symm (β₂ w), ?_, ?_⟩
      · rw [SetLike.mem_coe, ← hmem1]; simpa using (hmem2 w).2 hw
      · show β₂.symm (β₁ (β₁.symm (β₂ w))) = w
        simp
  have hz : γ x.1.fl.z = x.1.fl.z := by
    show β₂.symm (β₁ x.1.fl.z) = x.1.fl.z
    rw [hP1.2.2.1, ← hP2.2.2.1, LinearEquiv.symm_apply_apply]
  have hcong : ∀ w ∈ Lrep Λ x.1,
      γ w - w ∈ Ideal.span {(gS D : 𝓞 D.host.E)} • Λ ⊔ XLam Λ x.1 := by
    intro w hw
    obtain ⟨l, hl, hlw⟩ := h1 D u u' F0 Λ hΛ x w hw
    have e1 := (hP1.2.2.2 w hw l hl).1 hlw
    have e2 := (hP2.2.2.2 w hw l hl).1 hlw
    have hN : NgX Λ (gS D) (lf D F0) y.1 ≤
        Ideal.span {(gS D : 𝓞 D.host.E)} • Λ ⊔ XLam Λ y.1 := by
      unfold NgX
      exact sup_le (sup_le le_sup_left (h2 D u u' F0 Λ hΛ y)) le_sup_right
    have hd : β₁ w - β₂ w ∈ Ideal.span {(gS D : 𝓞 D.host.E)} • Λ ⊔ XLam Λ y.1 := by
      have : β₁ w - β₂ w = (l - β₂ w) - (l - β₁ w) := by abel
      rw [this]
      exact hN (Submodule.sub_mem _ e2 e1)
    let φ : (VS D).V →ₗ[𝓞 D.host.E] (VS D).V :=
      ((β₂⁻¹ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)
    have hΛφ : Λ.map φ = Λ := (aut_inv hP2.1).2
    have hφ : (Ideal.span {(gS D : 𝓞 D.host.E)} • Λ ⊔ XLam Λ y.1).map φ ≤
        Ideal.span {(gS D : 𝓞 D.host.E)} • Λ ⊔ XLam Λ x.1 := by
      rw [Submodule.map_sup, Submodule.map_smul'', hΛφ]
      refine sup_le le_sup_left (le_trans ?_ le_sup_right)
      rintro _ ⟨t, ⟨htΛ, htX⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hΛφ]; exact ⟨t, htΛ, rfl⟩
      · show β₂.symm t ∈ Xsp x.1
        rw [← hmem2]; simpa using htX
    have : γ w - w = φ (β₁ w - β₂ w) := by
      show β₂.symm (β₁ w) - w = β₂.symm (β₁ w - β₂ w)
      rw [map_sub, LinearEquiv.symm_apply_apply]
    rw [this]
    exact hφ ⟨_, hd, rfl⟩
  have hpos : 0 < Tu D u' := (D.mem u').A.T_prime.pos
  have key := h4 (VS D) D.R.rS (Tu D u') (gS D) x.1 Λ γ (fun τ => D.sp.cm.cmUnram.2.1 τ) hpos
    (gS_ge_three D hg) hΛ.2.1.1 (fun τ w hw hwX => h3 D (Tu D u') x.1 τ w hpos hw hwX) hA hXγ hz hcong v hv
  have : β₁ v - β₂ v = β₂ (γ v - v) := by
    rw [map_sub, hγv, LinearEquiv.apply_symm_apply]
  rw [this]
  exact (hmem2 _).2 key
end PI.UnitaryGroupMassFormula.BetaModX
