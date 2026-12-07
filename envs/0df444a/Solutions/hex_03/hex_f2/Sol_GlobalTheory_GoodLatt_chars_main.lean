-- Prove2me | solution 1 for GlobalTheory.GoodLatt.chars_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:26:48.448275+00:00
-- url     : https://prove2.me/submissions/c380810b-1daa-4048-98a9-b35a6f7d4bd1

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmegaStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriodsStatement
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_b3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobStableInertiaThrough
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaQlLeInertiaOfFiniteExtensionStatement
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemInerStatement
import Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameFieldGoodLatticePotentiallyCrystalline
import Theorems.hex_3a.hex_25.Thm_GlobalTheory_GoodLatt_orbit_pow
import Theorems.hex_78.hex_f8.Thm_GlobalTheory_GoodLatt_sInf_eq_frobPeriod
import Theorems.hex_c8.hex_64.Thm_GlobalTheory_GoodLatt_pow_val_add
import Theorems.hex_42.hex_2d.Thm_GlobalTheory_GoodLatt_pow_val_mul_pow
import Theorems.hex_8d.hex_3e.Thm_GlobalTheory_GoodLatt_zmod_eq_of_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_14.hex_c4.Thm_GlobalTheory_CrysInertDescent_conj_mem
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GoodLatt
namespace GlobalTheory.GoodLatt
theorem _root_.solution {G LL : Type} [Group G] [Field LL] (I IK H : Subgroup G) (W : G → LL → Prop)
    (l a e N : ℕ) [NeZero e] (Fr : G) (Sig : Finset (I →* LLˣ))
    (ha1 : 1 ≤ a) (hka : ∀ k, 1 ≤ k → k ≤ N → k ∣ a) (he1 : e + 1 = l ^ a)
    (hIK : IK ≤ I) (hHn : H.Normal) (hI : ∀ (F g : G), g ∈ I → F⁻¹ * g * F ∈ I)
    (hIKc : ∀ (τ g : G), g ∈ IK → τ⁻¹ * g * τ ∈ IK)
    (hdec : ∀ g ∈ I, ∃ s ∈ IK, s⁻¹ * g ∈ H)
    (hFS : FrobStable I Fr Sig) (h1 : 1 ∈ Sig) (hcard : Sig.card ≤ N)
    (hH : ∀ χ ∈ Sig, ∀ g : I, (g : G) ∈ H → χ g = 1)
    (hR : ∀ χ ∈ Sig, ∀ g h : I, (h : G) ∈ IK → (g : G) = Fr⁻¹ * h * Fr → χ h = χ g ^ l)
    (hw1 : ∀ g ∈ IK, ∃ w, W g w ∧ w ^ e = 1)
    (g0 : G) (hg0 : g0 ∈ IK) (w0 : LL) (hw0 : W g0 w0) (hprim : IsPrimitiveRoot w0 e)
    (hcx : ∀ χ ∈ Sig, (∀ g : I, (g : G) ∈ IK → χ g ^ e = 1) →
      ∃ c : ZMod e, ∀ g : I, (g : G) ∈ IK → ∀ w, W g w → ((χ g : LLˣ) : LL) = w ^ c.val) :
    ∃ Sig' : Finset (ZMod e), (∀ c ∈ Sig', (l : ZMod e) * c ∈ Sig') ∧ (0 : ZMod e) ∈ Sig' ∧
      Sig'.card ≤ N ∧ maxPeriod l Sig' = Formalism.MainNotions.ElementDenominator.rPrime I Fr Sig ∧
      ∀ χ ∈ Sig, ∃ c ∈ Sig', ∀ g : I, (g : G) ∈ IK → ∀ w, W g w → ((χ g : LLˣ) : LL) = w ^ c.val := by
  classical
  have horb : ∀ χ ∈ Sig, (∀ n : ℕ, ∃ b ∈ Sig, ∀ g : I, (g : G) ∈ IK → b g ^ (l ^ n) = χ g) ∧
      ∃ k, 1 ≤ k ∧ k ≤ Sig.card ∧ ∀ g : I, (g : G) ∈ IK → χ g ^ (l ^ k) = χ g :=
    fun χ hχ => orbit_pow I Fr (fun g => g ∈ IK) l (fun g hg => hI Fr g hg) Sig hFS hR χ hχ
  have hla : ∀ χ ∈ Sig, ∀ g : I, (g : G) ∈ IK → χ g ^ (l ^ a) = χ g := by
    intro χ hχ g hg
    obtain ⟨k, hk1, hkc, hk⟩ := (horb χ hχ).2
    obtain ⟨m, hm⟩ := hka k hk1 (hkc.trans hcard)
    rw [hm]
    clear hm
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hk g hg]
  have hre : ∀ χ ∈ Sig, ∀ g : I, (g : G) ∈ IK → χ g ^ e = 1 := by
    intro χ hχ g hg
    have := hla χ hχ g hg
    rw [← he1, pow_succ] at this
    exact mul_right_cancel (b := χ g) (by rw [one_mul]; exact this)
  have hc : ∀ χ ∈ Sig, ∃ c : ZMod e, ∀ g : I, (g : G) ∈ IK → ∀ w, W g w → ((χ g : LLˣ) : LL) = w ^ c.val :=
    fun χ hχ => hcx χ hχ (hre χ hχ)
  choose! cOf hcOf using hc
  let g0I : I := ⟨g0, hIK hg0⟩
  have hv0 : ∀ χ ∈ Sig, ((χ g0I : LLˣ) : LL) = w0 ^ (cOf χ).val :=
    fun χ hχ => hcOf χ hχ g0I hg0 w0 hw0
  have hw0e : w0 ^ e = 1 := hprim.pow_eq_one
  have hc1 : cOf 1 = 0 := by
    have := hv0 1 h1
    rw [MonoidHom.one_apply, Units.val_one] at this
    exact zmod_eq_of_pow hprim (by rw [← this, ZMod.val_zero, pow_zero])
  have hlst : ∀ χ ∈ Sig, ∃ b ∈ Sig, cOf b = (l : ZMod e) * cOf χ := by
    intro χ hχ
    obtain ⟨b, hb, hbχ⟩ := (horb χ hχ).1 (a - 1)
    refine ⟨b, hb, ?_⟩
    have ha1' : a - 1 + 1 = a := Nat.sub_add_cancel ha1
    have e1 : b g0I = χ g0I ^ l := by
      rw [← hbχ g0I hg0, ← pow_mul, ← pow_succ, ha1', hla b hb g0I hg0]
    have e2 := congrArg (fun u : LLˣ => (u : LL)) e1
    simp only [Units.val_pow_eq_pow_val] at e2
    rw [hv0 b hb, hv0 χ hχ] at e2
    have e3 : (l : ZMod e) * cOf χ = (l : ZMod e) ^ 1 * cOf χ := by rw [pow_one]
    rw [e3]
    exact zmod_eq_of_pow hprim (by rw [e2, pow_val_mul_pow w0 hw0e, pow_one])
  have hψ : ∀ χ₁ ∈ Sig, ∀ χ₂ ∈ Sig, ∀ g : I, (g : G) ∈ IK → ∀ w, W g w → w ^ e = 1 →
      (((χ₁ * χ₂⁻¹) g : LLˣ) : LL) = w ^ (cOf χ₁ - cOf χ₂).val := by
    intro χ₁ h₁ χ₂ h₂ g hg w hw hwe
    have hwne : w ≠ 0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne e)] at hwe
      exact zero_ne_one hwe
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      hcOf χ₁ h₁ g hg w hw, hcOf χ₂ h₂ g hg w hw]
    conv_lhs => rw [← sub_add_cancel (cOf χ₁) (cOf χ₂), pow_val_add w hwe]
    rw [mul_inv_cancel_right₀ (pow_ne_zero _ hwne)]
  have hsub : ∀ (k : ℕ) (g : G), g ∈ I → (Fr ^ k)⁻¹ * g * Fr ^ k ∈ I := fun k g hg => hI (Fr ^ k) g hg
  have hOrb : ∀ χ₁ ∈ Sig, ∀ χ₂ ∈ Sig,
      Formalism.MainNotions.ElementDenominator.orbLen I Fr (χ₁ * χ₂⁻¹) = frobPeriod l (cOf χ₁ - cOf χ₂) := by
    intro χ₁ h₁ χ₂ h₂
    have hRψ : ∀ g h : I, (h : G) ∈ IK → (g : G) = Fr⁻¹ * h * Fr →
        (χ₁ * χ₂⁻¹) h = (χ₁ * χ₂⁻¹) g ^ l := by
      intro g h hh hg
      rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.inv_apply,
        hR χ₁ h₁ g h hh hg, hR χ₂ h₂ g h hh hg, mul_pow, inv_pow]
    have hHψ : ∀ g : I, (g : G) ∈ H → (χ₁ * χ₂⁻¹) g = 1 := by
      intro g hg
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hH χ₁ h₁ g hg, hH χ₂ h₂ g hg, inv_one, mul_one]
    have hiter : ∀ (k : ℕ) (g : I), (g : G) ∈ IK →
        (χ₁ * χ₂⁻¹) g = (χ₁ * χ₂⁻¹) ⟨(Fr ^ k)⁻¹ * g * Fr ^ k, hsub k g g.2⟩ ^ (l ^ k) := by
      intro k
      induction k with
      | zero =>
        intro g hg
        have h0 : l ^ 0 = 1 := pow_zero l
        rw [h0, pow_one]
        congr 1
        apply Subtype.ext
        simp
      | succ k ih =>
        intro g hg
        rw [ih g hg, hRψ ⟨(Fr ^ (k + 1))⁻¹ * g * Fr ^ (k + 1), hsub (k + 1) g g.2⟩
          ⟨(Fr ^ k)⁻¹ * g * Fr ^ k, hsub k g g.2⟩ (hIKc (Fr ^ k) g hg)
          (by show (Fr ^ (k + 1))⁻¹ * (g : G) * Fr ^ (k + 1) = Fr⁻¹ * ((Fr ^ k)⁻¹ * (g : G) * Fr ^ k) * Fr
              rw [pow_succ]; group), ← pow_mul, ← pow_succ']
    have hQ : ∀ k, 1 ≤ k → ((∀ g h : I, (h : G) = (Fr ^ k)⁻¹ * g * Fr ^ k →
        (χ₁ * χ₂⁻¹) h = (χ₁ * χ₂⁻¹) g) ↔ (l : ZMod e) ^ k * (cOf χ₁ - cOf χ₂) = cOf χ₁ - cOf χ₂) := by
      intro k hk
      constructor
      · intro hq
        have e1 := hq g0I ⟨(Fr ^ k)⁻¹ * g0 * Fr ^ k, hsub k g0 g0I.2⟩ rfl
        have e2 := hiter k g0I hg0
        rw [e1] at e2
        have e3 := congrArg (fun u : LLˣ => (u : LL)) e2
        simp only [Units.val_pow_eq_pow_val] at e3
        rw [hψ χ₁ h₁ χ₂ h₂ g0I hg0 w0 hw0 hw0e] at e3
        exact zmod_eq_of_pow hprim (by rw [pow_val_mul_pow w0 hw0e, ← e3])
      · intro hdk g h hh
        obtain ⟨s, hs, hsu⟩ := hdec g g.2
        let sI : I := ⟨s, hIK hs⟩
        let uI : I := ⟨s⁻¹ * g, I.mul_mem (I.inv_mem (hIK hs)) g.2⟩
        have hg : g = sI * uI := by
          apply Subtype.ext
          show (g : G) = s * (s⁻¹ * g)
          group
        have hu : (χ₁ * χ₂⁻¹) uI = 1 := hHψ uI hsu
        let sk : I := ⟨(Fr ^ k)⁻¹ * s * Fr ^ k, hsub k s (hIK hs)⟩
        let uk : I := ⟨(Fr ^ k)⁻¹ * (s⁻¹ * g) * Fr ^ k, hsub k _ uI.2⟩
        have hh' : h = sk * uk := by
          apply Subtype.ext
          show (h : G) = ((Fr ^ k)⁻¹ * s * Fr ^ k) * ((Fr ^ k)⁻¹ * (s⁻¹ * (g : G)) * Fr ^ k)
          rw [hh]
          group
        have huk : (χ₁ * χ₂⁻¹) uk = 1 := hHψ uk (by
          have := hHn.conj_mem _ hsu (Fr ^ k)⁻¹
          rw [inv_inv] at this
          exact this)
        have hskIK : (sk : G) ∈ IK := hIKc (Fr ^ k) s hs
        have hsk : (χ₁ * χ₂⁻¹) sI = (χ₁ * χ₂⁻¹) sk := by
          rw [hiter k sI hs]
          show (χ₁ * χ₂⁻¹) sk ^ (l ^ k) = (χ₁ * χ₂⁻¹) sk
          obtain ⟨w, hw, hwe⟩ := hw1 _ hskIK
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, hψ χ₁ h₁ χ₂ h₂ sk hskIK w hw hwe, ← pow_val_mul_pow w hwe, hdk]
        rw [hh', hg, map_mul, map_mul, hu, huk, mul_one, mul_one, hsk]
    have hset : {k : ℕ | 1 ≤ k ∧ ∀ g h : I, (h : G) = (Fr ^ k)⁻¹ * g * Fr ^ k →
        (χ₁ * χ₂⁻¹) h = (χ₁ * χ₂⁻¹) g} =
        {k | 1 ≤ k ∧ (l : ZMod e) ^ k * (cOf χ₁ - cOf χ₂) = cOf χ₁ - cOf χ₂} := by
      ext k
      constructor
      · rintro ⟨hk, hq⟩
        exact ⟨hk, (hQ k hk).1 hq⟩
      · rintro ⟨hk, hq⟩
        exact ⟨hk, (hQ k hk).2 hq⟩
    have hla' : (l : ZMod e) ^ a = 1 := by
      have : ((l ^ a : ℕ) : ZMod e) = 1 := by rw [← he1]; simp
      exact_mod_cast this
    unfold Formalism.MainNotions.ElementDenominator.orbLen
    rw [hset]
    exact sInf_eq_frobPeriod l _ a ha1 (by rw [hla', one_mul])
  refine ⟨Sig.image cOf, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, hb, hbc⟩ := hlst χ hχ
    exact Finset.mem_image.2 ⟨b, hb, hbc⟩
  · exact Finset.mem_image.2 ⟨1, h1, hc1⟩
  · exact Finset.card_image_le.trans hcard
  · unfold maxPeriod Formalism.MainNotions.ElementDenominator.rPrime
    apply le_antisymm
    · apply Finset.sup_le
      rintro ⟨c₁, c₂⟩ hp
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.1 hp
      obtain ⟨χ₁, h₁, rfl⟩ := Finset.mem_image.1 hc₁
      obtain ⟨χ₂, h₂, rfl⟩ := Finset.mem_image.1 hc₂
      show frobPeriod l (cOf χ₁ - cOf χ₂) ≤ _
      rw [← hOrb χ₁ h₁ χ₂ h₂]
      exact Finset.le_sup (f := fun p : (I →* LLˣ) × (I →* LLˣ) => Formalism.MainNotions.ElementDenominator.orbLen I Fr (p.1 * p.2⁻¹))
        (Finset.mem_product.2 ⟨h₁, h₂⟩ : (χ₁, χ₂) ∈ Sig ×ˢ Sig)
    · apply Finset.sup_le
      rintro ⟨χ₁, χ₂⟩ hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
      simp only at h₁ h₂
      show Formalism.MainNotions.ElementDenominator.orbLen I Fr (χ₁ * χ₂⁻¹) ≤ _
      rw [hOrb χ₁ h₁ χ₂ h₂]
      exact Finset.le_sup (f := fun p : ZMod e × ZMod e => frobPeriod l (p.1 - p.2))
        (Finset.mem_product.2 ⟨Finset.mem_image_of_mem cOf h₁, Finset.mem_image_of_mem cOf h₂⟩ :
          (cOf χ₁, cOf χ₂) ∈ Sig.image cOf ×ˢ Sig.image cOf)
  · intro χ hχ
    exact ⟨cOf χ, Finset.mem_image_of_mem _ hχ, hcOf χ hχ⟩
end GlobalTheory.GoodLatt
