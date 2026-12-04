-- Prove2me | solution 1 for GlobalTheory.FiniteRadon.eq_zero_of_hyperplane_sums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:32:55.341308+00:00
-- url     : https://prove2.me/submissions/bad7f46b-a5f1-4712-b0a7-b53c11679b4b

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_43.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSums
import Theorems.hex_93.hex_29.Thm_GlobalTheory_FiniteRadon_card_annihilator_mul
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.FiniteRadon
namespace GlobalTheory.FiniteRadon
theorem _root_.solution (k W M : Type) [Field k] [Fintype k] [DecidableEq k]
    [AddCommGroup W] [Module k W] [Finite W] [AddCommGroup M] [Module ℂ M] (ψ : W → M)
    (_h0 : ψ 0 = 0)
    (h1 : ∀ g : Module.Dual k W, g ≠ 0 → ∑ᶠ x ∈ {x | g x = 1}, ψ x = 0)
    (h2 : ∀ x, ∑ a : kˣ, ψ ((a : k) • x) = 0) (x0 : W) : ψ x0 = 0 := by
  classical
  haveI : Fintype W := Fintype.ofFinite W
  haveI : Finite (Module.Dual k W) :=
    Finite.of_injective (fun g : Module.Dual k W => (g : W → k)) DFunLike.coe_injective
  haveI : Fintype (Module.Dual k W) := Fintype.ofFinite _
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have hcancel : ∀ (n : ℕ) (m : M), n ≠ 0 → n • m = 0 → m = 0 := by
    intro n m hn h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [← Nat.cast_smul_eq_nsmul ℂ] at h
    rw [← one_smul ℂ m, ← inv_mul_cancel₀ hn', mul_smul, h, smul_zero]
  have A : ∀ (g : Module.Dual k W) (t : k), ∑ x, (if g x = t then ψ x else 0) = 0 := by
    intro g t
    by_cases ht : t = 0
    · subst ht
      apply hcancel (Fintype.card kˣ) _ Fintype.card_ne_zero
      have e : ∀ a : kˣ, ∑ x, (if g x = 0 then ψ x else 0)
          = ∑ x, (if g x = 0 then ψ ((a : k) • x) else 0) := by
        intro a
        rw [← Equiv.sum_comp (MulAction.toPerm a)]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [MulAction.toPerm, Units.smul_def]
      rw [← Finset.card_univ, ← Finset.sum_const, Finset.sum_congr rfl (fun a _ => e a),
        Finset.sum_comm]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : g x = 0
      · simp only [hx, if_true]; exact h2 x
      · simp [hx]
    · by_cases hg : g = 0
      · subst hg
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [Ne.symm ht]
      · have h := h1 (t⁻¹ • g) (smul_ne_zero (inv_ne_zero ht) hg)
        rw [finsum_mem_def, finsum_eq_sum_of_fintype] at h
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun x _ => ?_
        have : (t⁻¹ • g) x = 1 ↔ g x = t := by
          simp only [LinearMap.smul_apply, smul_eq_mul]
          rw [inv_mul_eq_one₀ ht, eq_comm]
        simp only [Set.indicator_apply, Set.mem_setOf_eq, this]
  have T : ∑ x, ψ x = 0 := by simpa using A 0 0
  have B : ∑ x, (Finset.univ.filter (fun g : Module.Dual k W => g (x - x0) = 0)).card • ψ x
      = 0 := by
    have : ∑ g : Module.Dual k W, ∑ x, (if g x = g x0 then ψ x else 0) = 0 :=
      Finset.sum_eq_zero fun g _ => A g _
    rw [Finset.sum_comm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    simp only [map_sub, sub_eq_zero]
  set N := Fintype.card (Module.Dual k W) with hN
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card k = r + 1 := ⟨Fintype.card k - 1, by omega⟩
  have C : ∀ x, Fintype.card k •
      ((Finset.univ.filter (fun g : Module.Dual k W => g (x - x0) = 0)).card • ψ x)
      = N • ψ x + (if x = x0 then (r * N) • ψ x0 else 0) := by
    intro x
    rw [← mul_smul]
    by_cases hx : x = x0
    · subst hx
      simp only [sub_self, map_zero, Finset.filter_true, Finset.card_univ, if_true, hr]
      rw [← add_smul]; congr 1; ring
    · have := card_annihilator_mul k W (x - x0) (sub_ne_zero.mpr hx)
      rw [if_neg hx, add_zero, hN, ← this]
      congr!
  have D := congrArg (fun m => Fintype.card k • m) B
  simp only [Finset.smul_sum, C] at D
  simp only [smul_zero, Finset.sum_add_distrib, ← Finset.smul_sum, T,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add] at D
  exact hcancel _ _ (Nat.mul_ne_zero (show r ≠ 0 by omega) Fintype.card_ne_zero) D
end GlobalTheory.FiniteRadon
