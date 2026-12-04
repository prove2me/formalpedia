-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.exists_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:38:44.789402+00:00
-- url     : https://prove2.me/submissions/a48a7df8-3c49-49df-9e27-1d531f74d5d5

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
import Theorems.hex_70.hex_ba.Thm_GlobalTheory_HWL_FixedBasis_shift_mem
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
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
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {H R M : Type} [Group H] [CommRing R] [AddCommGroup M] [Module R M]
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution (σ : H → R → R) (τ : H → M →+ M) (hmul : ∀ g h x, τ (g * h) x = τ g (τ h x))
    (hsm : ∀ g c x, τ g (c • x) = σ g c • τ g x)
    (J : ℕ → Submodule R M) (hJ : ∀ n g, ∀ x ∈ J n, τ g x ∈ J n)
    (hcomp : ∀ f : ℕ → M, (∀ n, f (n + 1) - f n ∈ J n) → ∃ L, ∀ n, f n - L ∈ J n)
    (hsep : ∀ x, (∀ n, x ∈ J n) → x = 0)
    (𝒩 : Set (Subgroup H)) (hnorm : ∀ N ∈ 𝒩, N.Normal)
    (hdir : ∀ N ∈ 𝒩, ∀ N' ∈ 𝒩, ∃ N'' ∈ 𝒩, N'' ≤ N ∧ N'' ≤ N')
    (htr : ∀ N ∈ 𝒩, ∃ (_ : Fintype (H ⧸ N)) (b : R), (∀ ν ∈ N, σ ν b = b) ∧
      ∑ q : H ⧸ N, σ q.out b = 1)
    (x₀ : M) (hx₀ : ∀ m, ∃ N ∈ 𝒩, ∀ ν ∈ N, τ ν x₀ - x₀ ∈ J m)
    (N₀ : Subgroup H) (hN₀ : N₀ ∈ 𝒩) [Fintype (H ⧸ N₀)] (h₀ : ∀ ν ∈ N₀, τ ν x₀ - x₀ ∈ J 0)
    (y : R) (hy : ∀ ν ∈ N₀, σ ν y = y) :
    ∃ x, (∀ h, τ h x = x) ∧ ∑ q : H ⧸ N₀, σ q.out y • τ q.out x₀ - x ∈ J 0 := by
  let Sm : M → Prop := fun x => ∀ m, ∃ N ∈ 𝒩, ∀ ν ∈ N, τ ν x - x ∈ J m
  have av : ∀ (m : ℕ) (x : M), Sm x → ∀ N ∈ 𝒩, ∀ [Fintype (H ⧸ N)], (∀ ν ∈ N, τ ν x - x ∈ J m) →
      ∀ c : R, (∀ ν ∈ N, σ ν c = c) → Sm (∑ q : H ⧸ N, τ q.out (c • x)) ∧
        ∀ h, τ h (∑ q : H ⧸ N, τ q.out (c • x)) - ∑ q : H ⧸ N, τ q.out (c • x) ∈ J m := by
    intro m x hx N hN _ hNx c hc
    refine ⟨fun k => ?_, shift_mem τ hmul (J m).toAddSubgroup (hJ m) N _ fun ν hν => ?_⟩
    · obtain ⟨N₁, hN₁, h₁⟩ := hx k
      obtain ⟨N₂, hN₂, hle, hle'⟩ := hdir N hN N₁ hN₁
      refine ⟨N₂, hN₂, fun ν hν => ?_⟩
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine (J k).sum_mem fun q _ => ?_
      have hν' := (hnorm N₂ hN₂).conj_mem' ν hν q.out
      have e : ν * q.out = q.out * (q.out⁻¹ * ν * q.out) := by group
      rw [← hmul, e, hmul, ← map_sub, hsm, hc _ (hle hν'), ← smul_sub]
      exact hJ k _ _ ((J k).smul_mem _ (h₁ _ (hle' hν')))
    · rw [hsm, hc ν hν, ← smul_sub]
      exact (J m).smul_mem _ (hNx ν hν)
  let X : ℕ → Type := fun n => {x : M // Sm x ∧ ∀ h, τ h x - x ∈ J n}
  have step : ∀ n (a : X n), ∃ a' : X (n + 1), a'.1 - a.1 ∈ J n := by
    intro n a
    obtain ⟨N, hN, h₁⟩ := a.2.1 (n + 1)
    obtain ⟨_, b, hb, hb1⟩ := htr N hN
    refine ⟨⟨_, av (n + 1) a.1 a.2.1 N hN h₁ b hb⟩, ?_⟩
    have e : a.1 = ∑ q : H ⧸ N, σ q.out b • a.1 := by rw [← Finset.sum_smul, hb1, one_smul]
    change ∑ q : H ⧸ N, τ q.out (b • a.1) - a.1 ∈ J n
    conv => enter [2, 2]; rw [e]
    rw [← Finset.sum_sub_distrib]
    refine (J n).sum_mem fun q _ => ?_
    rw [hsm, ← smul_sub]
    exact (J n).smul_mem _ (a.2.2 _)
  choose nx hnx using step
  let f : ∀ n, X n := fun n => Nat.rec ⟨_, av 0 x₀ hx₀ N₀ hN₀ h₀ y hy⟩ nx n
  obtain ⟨L, hL⟩ := hcomp (fun n => (f n).1) fun n => hnx n (f n)
  refine ⟨L, fun h => sub_eq_zero.1 (hsep _ fun n => ?_), ?_⟩
  · have e : τ h L - L = (τ h (f n).1 - (f n).1) + ((f n).1 - L) - τ h ((f n).1 - L) := by
      rw [map_sub]; abel
    rw [e]
    exact (J n).sub_mem ((J n).add_mem ((f n).2.2 h) (hL n)) (hJ n _ _ (hL n))
  · have := hL 0
    simp only [← hsm]
    exact this
end GlobalTheory.HWL.FixedBasis
