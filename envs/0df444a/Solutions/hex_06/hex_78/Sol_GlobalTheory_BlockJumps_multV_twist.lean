-- Prove2me | solution 1 for GlobalTheory.BlockJumps.multV_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:38:14.969123+00:00
-- url     : https://prove2.me/submissions/65ee6fb5-5033-4d16-be5c-563d14ecfd56

import Mathlib
import Definitions.hex_c6.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockJumpCount
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankAddOfBiprod
import Definitions.hex_44.hex_f1.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_SecondTwistCrystallineSmallOfJumpsOfCrys
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDRAndDdRLeFilZeroOfTwist
import Definitions.hex_c5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteJumpsInfFiltration
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Theorems.hex_d5.hex_f4.Thm_GlobalTheory_BlockJumps_exists_eigen_line
import Theorems.hex_9b.hex_09.Thm_GlobalTheory_BlockJumps_eq_zero_of_twist_mem
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_df.hex_67.Thm_GlobalTheory_Cmp_SmallJumps_filV_anti
import Theorems.hex_ef.hex_8b.Thm_GlobalTheory_drTwistMap_apply
import Theorems.hex_f5.hex_b7.Thm_GlobalTheory_drTwistMap_injective
import Theorems.hex_b1.hex_38.Thm_GlobalTheory_drTwist_pow_mem
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_drTwist_range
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
noncomputable section
open GlobalTheory GlobalTheory.BlockJumps
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Module TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke.BlockJumpCount GlobalTheory.HTW.SumJumps GlobalTheory.Cmp.SmallJumps
open ReciprocityTheory.Gal (cycZ)
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace GlobalTheory.BlockJumps
theorem _root_.solution [Algebra.IsSeparable Qp K] (hs : ∃ s ∈ PD.Fil (-1), PD.ι PD.t * s = 1)
    (ρ : Representation LL G LL) (e : ℕ)
    (h : ∀ g x, ρ g x = ((algebraMap Qp LL (PD.χ g : Qp))⁻¹) ^ e • x) (τ : K →ₐ[Qp] LL) (a : ℤ) :
    multV PD ρ τ a = if a = e then 1 else 0 := by
  haveI := PD.finK
  have hr := drTwist_range PD ρ e h
  set Ψ := AlgebraTensorModule.map (LinearMap.id : LL →ₗ[LL] LL) (drTwistMap PD e) with hΨ
  have hinj : Function.Injective Ψ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := LL) _ (drTwistMap_injective PD e)
  have hm : ∀ (c : K) y, mulVdR (LL := LL) c (Ψ y) = Ψ (((1 : LL) ⊗ₜ[Qp] c) * y) := by
    intro c y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul v k => simp [hΨ, mulVdR, drTwistMap_apply, mul_assoc]
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  obtain ⟨u, hu0, hu⟩ := exists_eigen_line τ
  have hE : DdRE PD ρ τ = Submodule.span LL {Ψ u} := by
    rw [← Set.image_singleton, ← Submodule.map_span]
    ext x
    simp only [DdRE, ← hr, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, Submodule.mem_map, ← hu]
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, fun c => hinj (by rw [← hm, hy, map_smul]), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, rfl⟩, fun c => by rw [hm, hy, map_smul]⟩
  have h1 : finrank LL (DdRE PD ρ τ) = 1 := by
    rw [hE]
    exact finrank_span_singleton fun h0 => hu0 (hinj (h0.trans (map_zero _).symm))
  have hle : DdR PD ρ ≤ FilV PD (LL := LL) (V := LL) e := by
    rw [← hr]
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul v k =>
      refine ⟨v ⊗ₜ ⟨drTwistMap PD e k, ?_⟩, rfl⟩
      rw [drTwistMap_apply, ← Algebra.smul_def]
      exact (PD.Fil _).smul_mem _ (drTwist_pow_mem PD e)
  have hbot : DdR PD ρ ⊓ FilV PD (LL := LL) (V := LL) ((e : ℤ) + 1) = ⊥ := by
    rw [← hr, eq_bot_iff]
    rintro _ ⟨⟨y, rfl⟩, z, hz⟩
    let q := ((PD.Fil ((e : ℤ) + 1)).restrictScalars Qp).mkQ
    have hq : Function.Injective (q ∘ₗ drTwistMap PD e) := by
      rw [injective_iff_map_eq_zero]
      intro k hk
      exact eq_zero_of_twist_mem PD hs e k ((Submodule.Quotient.mk_eq_zero _).1 hk)
    have h2 : LinearMap.lTensor LL (q ∘ₗ drTwistMap PD e) y = 0 := by
      rw [LinearMap.lTensor_comp_apply]
      change LinearMap.lTensor LL q (Ψ y) = 0
      rw [← hz]
      change LinearMap.lTensor LL q (LinearMap.lTensor LL _ z) = 0
      have h3 : q ∘ₗ ((PD.Fil ((e : ℤ) + 1)).restrictScalars Qp).subtype = 0 :=
        LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).2 x.2
      rw [← LinearMap.lTensor_comp_apply, h3, LinearMap.lTensor_zero, LinearMap.zero_apply]
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := LL) _ hq
      (h2.trans (map_zero _).symm)
    rw [this, map_zero]
    exact Submodule.zero_mem _
  have key : ∀ b : ℤ, (finrank LL (FildR PD ρ τ b) : ℤ) = if b ≤ e then 1 else 0 := by
    intro b
    split_ifs with hb
    · rw [show FildR PD ρ τ b = DdRE PD ρ τ from
        inf_eq_left.2 (inf_le_left.trans (hle.trans (filV_anti PD hb))), h1, Nat.cast_one]
    · rw [show FildR PD ρ τ b = ⊥ from eq_bot_iff.2 (hbot ▸ inf_le_inf inf_le_left
        (filV_anti PD (by omega))), finrank_bot, Nat.cast_zero]
  rw [multV, key, key]
  split_ifs <;> omega
end GlobalTheory.BlockJumps
