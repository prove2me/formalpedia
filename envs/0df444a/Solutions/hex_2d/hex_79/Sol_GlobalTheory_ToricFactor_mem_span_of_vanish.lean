-- Prove2me | solution 1 for GlobalTheory.ToricFactor.mem_span_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:20:12.747181+00:00
-- url     : https://prove2.me/submissions/6156b6e0-f587-48cf-a413-31c9b683ce2d

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
open MvPolynomial
namespace GlobalTheory.ToricFactor
theorem _root_.solution {σ O O' : Type} [Finite σ] [CommRing O] [CommRing O'] [IsDomain O'] (f : O →+* O')
    (hf : Function.Injective f) (b : σ → MvPolynomial σ O) (S : σ → Finset O') (hS : ∀ i, (S i).Nonempty)
    (hb : ∀ i, map f (b i) = ∏ r ∈ S i, (X i - C r)) (h : MvPolynomial σ O)
    (hev : ∀ x : σ → O', (∀ i, x i ∈ S i) → eval₂ f x h = 0) : h ∈ Ideal.span (Set.range b) := by
  classical
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  let m : MonomialOrder σ := MonomialOrder.degLex
  have hdeg : ∀ i, m.degree (b i) = Finsupp.single i (S i).card := by
    intro i
    have h1 : m.degree (map f (b i)) = m.degree (b i) := by
      unfold MonomialOrder.degree
      rw [support_map_of_injective _ hf]
    rw [← h1, hb, m.degree_prod_of_regular]
    · simp [Finset.sum_congr rfl (fun r _ ↦ m.degree_X_sub_C i r)]
    · intro r _
      rw [m.monic_X_sub_C]
      exact isRegular_one
  have hlc : ∀ i, m.leadingCoeff (b i) = 1 := by
    intro i
    apply hf
    have h1 : m.degree (map f (b i)) = m.degree (b i) := by
      unfold MonomialOrder.degree
      rw [support_map_of_injective _ hf]
    have h2 : m.Monic (map f (b i)) := by
      rw [hb]
      exact MonomialOrder.Monic.prod (fun r _ ↦ m.monic_X_sub_C i r)
    have h3 := h2.leadingCoeff_eq_one
    unfold MonomialOrder.leadingCoeff at h3 ⊢
    rw [h1, coeff_map] at h3
    rw [h3, map_one]
  obtain ⟨g, r, hfg, -, hr⟩ := m.div (b := b) (fun i => by rw [hlc]; exact isUnit_one) h
  have hmem : Finsupp.linearCombination (MvPolynomial σ O) b g ∈ Ideal.span (Set.range b) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  suffices r = 0 by rw [hfg, this, add_zero]; exact hmem
  apply map_injective f hf
  rw [map_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ S
  · intro i
    rw [degreeOf_eq_sup, support_map_of_injective _ hf, Finset.sup_lt_iff (by simp [hS i])]
    intro c hc
    have := hr c hc i
    rw [hdeg, Finsupp.single_le_iff] at this
    exact not_le.1 this
  · intro x hx
    have h0 := hev x hx
    rw [hfg, eval₂_add, Finsupp.linearCombination_apply, Finsupp.sum, eval₂_sum, Finset.sum_eq_zero, zero_add] at h0
    · rw [eval_map, h0]
    · intro i _
      rw [smul_eq_mul, eval₂_mul, ← eval_map f x (b i), hb, map_prod, Finset.prod_eq_zero (hx i), mul_zero]
      simp
end GlobalTheory.ToricFactor
