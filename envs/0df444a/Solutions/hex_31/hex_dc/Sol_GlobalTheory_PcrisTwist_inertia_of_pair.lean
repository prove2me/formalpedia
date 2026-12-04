-- Prove2me | solution 1 for GlobalTheory.PcrisTwist.inertia_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:35.923469+00:00
-- url     : https://prove2.me/submissions/853122fe-7bca-4d2a-a328-b6170ac28636

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgClosureTensorBcrisToBdRInjective
import Definitions.hex_23.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisRegularOfTensorInj
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateTwistMultiplicationIntertwines
import Theorems.hex_d9.hex_82.Thm_GlobalTheory_PcrisTwist_mem_eig
import Theorems.hex_e5.hex_39.Thm_GlobalTheory_PcrisTwist_le_iSup_eig
import Theorems.hex_24.hex_b3.Thm_GlobalTheory_PcrisTwist_pairB_tmul
import Theorems.hex_5f.hex_d5.Thm_GlobalTheory_PcrisTwist_pairB_mB
import Theorems.hex_c4.hex_88.Thm_GlobalTheory_PcrisTwist_act_pairB
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_PcrisTwist_pairB_sep
import Theorems.hex_da.hex_e3.Thm_GlobalTheory_PcrisTwist_isCrys_of_pair
import Theorems.hex_44.hex_7a.Thm_GlobalTheory_PcrisTwist_mem_Dpcris
import Theorems.hex_e7.hex_3a.Thm_GlobalTheory_PcrisTwist_act_mem_Dpcris
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_86.hex_12.Thm_GlobalTheory_FontCmp_cmp_ind
import Theorems.hex_22.hex_4f.Thm_GlobalTheory_RegularRing_comparison_bijective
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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


attribute [local simp] GlobalTheory.PcrisTwist.pairB_tmul

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.Pass GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.PcrisTwist
variable {G : Type} [Group G] {Qp K₀ K K₀' K' : Type} [Field Qp] [Field K₀] [Field K]
    [Field K₀'] [Field K']
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    [Algebra Qp K₀'] [Algebra Qp K'] [Algebra K₀' K'] [IsScalarTower Qp K₀' K']
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra K₀' B] [IsScalarTower Qp K₀' B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower Qp K' BdR]
    [IsScalarTower K₀' K' BdR] [IsScalarTower Qp K₀' BdR]
    (PC : PotCrysData G Qp K₀ K K₀' K' B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {U : Type} [AddCommGroup U] [Module LL U] [Module Qp U] [IsScalarTower Qp LL U]
    {W : Type} [AddCommGroup W] [Module LL W] [Module Qp W] [IsScalarTower Qp LL W]
variable [IsDomain B] [FiniteDimensional Qp LL]
namespace GlobalTheory.PcrisTwist
theorem _root_.solution [FiniteDimensional LL V] [FiniteDimensional LL U] [FiniteDimensional LL W]
    (hf : FracInv PC.PD') (hu : LineUnit PC.PD')
    {ρ : Representation LL G V} {σ : Representation LL G U} {τ : Representation LL G W}
    {m : V →ₗ[LL] U →ₗ[LL] W} (hm : ∀ g v u, m (ρ g v) (σ g u) = τ g (m v u)) (hi : Function.Injective m)
    (hσ : PC.IsPotCrys σ) (hτ : PC.IsPotCrys τ) {S SU SW : Finset (PC.Iner →* LLˣ)}
    (hU : PC.InertiaThrough σ SU) (hW : PC.InertiaThrough τ SW)
    (hS : ∀ b, b ∈ S ↔ ∃ w ∈ SW, ∃ u ∈ SU, b = w * u⁻¹) :
    PC.IsPotCrys ρ ∧ PC.InertiaThrough ρ S := by
  refine ⟨isCrys_of_pair PC.PD' hf hu (m := m) (fun g v u => hm g v u) hi hσ hτ, ?_, ?_, ?_⟩
  · intro b hb g hg
    obtain ⟨w, hw, u, hu, rfl⟩ := (hS b).1 hb
    simp [hW.1 w hw g hg, hU.1 u hu g hg]
  · intro b hb
    obtain ⟨w, hw, u, hu, rfl⟩ := (hS b).1 hb
    refine Nat.Coprime.coprime_dvd_left (Commute.all w u⁻¹).orderOf_mul_dvd_mul_orderOf ?_
    rw [orderOf_inv]
    exact Nat.Coprime.mul_left (hW.2.1 w hw) (hU.2.1 u hu)
  refine le_antisymm ?_ (iSup₂_le fun _ _ => inf_le_left)
  refine le_iSup_eig (J := {p : (PC.Iner →* LLˣ) × (U ⊗[Qp] B) // p.1 ∈ SU ∧ p.2 ∈ PC.Eig σ PC.Iner p.1})
    S (fun g : PC.Iner => actVB PC.PD ρ g) _ (fun g x hx => act_mem_Dpcris PC ρ g x hx)
    (fun j => (pairB Qp B m).flip j.1.2)
    (fun j g => (((j.1.1 g)⁻¹ : LLˣ) : LL) • actVB PC.PD τ g) ?_ ?_ ?_
  · rintro ⟨⟨a, y⟩, ha, hy⟩ g x
    have h1 := act_pairB PC.PD hm g x y
    rw [(mem_eig _ _ _).1 hy.2 g, map_smul] at h1
    simp only [LinearMap.flip_apply, LinearMap.smul_apply, ← h1, smul_smul, Units.inv_mul, one_smul]
  · rintro ⟨⟨a, y⟩, ha, hy⟩ x hx
    have h1 : pairB Qp B m x y ∈ PC.Dpcris τ := by
      rw [mem_Dpcris]
      intro h
      rw [← act_pairB PC.PD hm, (mem_Dpcris PC _ _).1 hx, (mem_Dpcris PC _ _).1 hy.1]
    rw [hW.2.2] at h1
    refine SetLike.le_def.1 (iSup₂_le fun w hw z hz => ?_) h1
    refine Submodule.mem_iSup_of_mem (w * a⁻¹) (Submodule.mem_iSup_of_mem ((hS _).2 ⟨w, hw, a, ha, rfl⟩) ?_)
    refine (mem_eig _ _ _).2 fun g => ?_
    have h2 : actVB PC.PD τ g z = _ := (mem_eig _ _ _).1 hz.2 g
    simp [h2, smul_smul, mul_comm]
  · intro x hx
    have h1 : PC.Dpcris σ ≤ LinearMap.ker (pairB Qp B m x) := by
      rw [hU.2.2]
      exact iSup₂_le fun a ha y hy => hx ⟨(a, y), ha, hy⟩
    refine pairB_sep hi x fun y => ?_
    induction y using cmp_ind PC.PD' (comparison_bijective PC.PD' hf hu _ hσ) with
    | h0 => simp
    | hadd y y' h h' => rw [map_add, h, h', add_zero]
    | hb b d => rw [pairB_mB, h1 d.2, map_zero]
end GlobalTheory.PcrisTwist
