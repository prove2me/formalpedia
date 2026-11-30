-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jm_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:13.703181+00:00
-- url     : https://prove2.me/submissions/eb7eb985-dc9b-406b-a2a2-3a893fcbdd28

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {n nS : ℕ} (q : O) (hq : q ≠ 0)
    (a : Fin nS → O) (cc : Fin n → Fin nS → O) (X : Fin nS → Fin n → O)
    (h : ∀ j k, ∑ i, cc j i * a i * X i k = if j = k then q else 0) :
    n ≤ Nat.card {i : Fin nS // a i ∣ q} := by
  classical
  have hm : ∀ i, ∃ μ α : O, a i = α + q * μ ∧ μ ∈ IsLocalRing.maximalIdeal O ∧ (¬ a i ∣ q → α = 0) := by
    intro i
    by_cases hd : a i ∣ q
    · exact ⟨0, a i, by simp, Ideal.zero_mem _, fun h => absurd hd h⟩
    · rcases ValuationRing.dvd_total (a i) q with h1 | h1
      · exact absurd h1 hd
      · obtain ⟨m, hm⟩ := h1
        refine ⟨m, 0, by rw [hm, zero_add], ?_, fun _ => rfl⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨w, rfl⟩ := hu
        exact hd ⟨((w⁻¹ : Oˣ) : O), by rw [hm, mul_assoc, Units.mul_inv, mul_one]⟩
  choose μ α h1 h2 h3 using hm
  let Y : Matrix (Fin n) (Fin n) O := fun j k => ∑ i, cc j i * μ i * X i k
  have hZ : ∀ j k, ∑ i, cc j i * α i * X i k = q * ((1 - Y) j k) := by
    intro j k
    have e1 : ∑ i, cc j i * a i * X i k = ∑ i, cc j i * α i * X i k + q * Y j k := by
      show _ = _ + q * ∑ i, cc j i * μ i * X i k
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [h1 i]; ring
    have e2 := h j k
    rw [e1] at e2
    rw [Matrix.sub_apply, Matrix.one_apply, mul_sub]
    have e3 : q * (if j = k then (1 : O) else 0) = if j = k then q else 0 := by
      split_ifs <;> simp
    rw [e3, ← e2]; ring
  have hY : ∀ j k, Y j k ∈ IsLocalRing.maximalIdeal O := by
    intro j k
    refine Ideal.sum_mem _ fun i _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (h2 i))
  have hdet : (1 - Y).det ≠ 0 := by
    intro h0
    have e1 : (IsLocalRing.residue O) (1 - Y).det = ((IsLocalRing.residue O).mapMatrix (1 - Y)).det :=
      RingHom.map_det _ _
    have e2 : (IsLocalRing.residue O).mapMatrix (1 - Y) = 1 := by
      ext j k
      have : (IsLocalRing.residue O) (Y j k) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 (hY j k)
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, map_sub, this, sub_zero,
        Matrix.one_apply]
      split_ifs <;> simp
    rw [e2, Matrix.det_one, h0, map_zero] at e1
    exact zero_ne_one e1
  let ψ : (Fin n → O) →ₗ[O] ({i : Fin nS // a i ∣ q} → O) :=
    (Matrix.of fun (i : {i : Fin nS // a i ∣ q}) (k : Fin n) => X i.1 k).mulVecLin
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∀ i : Fin nS, a i ∣ q → ∑ k, X i k * x k = 0 := by
      intro i hi
      have := congrFun hx ⟨i, hi⟩
      simpa [ψ, Matrix.mulVec, dotProduct] using this
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    funext j
    have e1 : q * ((1 - Y).mulVec x j) = 0 := by
      show q * ∑ k, (1 - Y) j k * x k = 0
      rw [Finset.mul_sum]
      have : ∀ k, q * ((1 - Y) j k * x k) = ∑ i, cc j i * α i * (X i k * x k) := by
        intro k
        rw [← mul_assoc, ← hZ, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; ring
      simp only [this]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.mul_sum]
      by_cases hi : a i ∣ q
      · rw [hx' i hi, mul_zero]
      · rw [h3 i hi, mul_zero, zero_mul]
    exact (mul_eq_zero.1 e1).resolve_left hq
  have := LinearMap.finrank_le_finrank_of_injective hψ
  rw [Nat.card_eq_fintype_card]
  simpa using this
end Formalism.MainNotions.G.LatticeSystems
