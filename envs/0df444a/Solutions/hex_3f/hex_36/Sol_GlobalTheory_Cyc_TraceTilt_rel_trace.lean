-- Prove2me | solution 1 for GlobalTheory.Cyc.TraceTilt.rel_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:18:25.731343+00:00
-- url     : https://prove2.me/submissions/cab238d1-63ed-4c60-baa4-5096e47a1daf

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_1f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjectiveStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumTranslateEq
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsLast
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Theorems.hex_fe.hex_fd.Thm_GlobalTheory_Cyc_TraceTilt_exists_reps
import Theorems.hex_1e.hex_3f.Thm_GlobalTheory_Cyc_TraceTilt_sum_shift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_44.Thm_GlobalTheory_T_cyclotomicTower_trace_almost_surjective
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.TraceTilt
theorem _root_.solution (hn : ∀ (g : GQ l) (x : Om l), ‖g x‖ = ‖x‖) (K : FinExt l)
    (L : IntermediateField ℚ_[l] (Om l)) (S : Finset (GQ l)) (hKL : Kinf K ≤ L)
    (hst : ∀ h ∈ Hinf K, ∀ x ∈ L, h x ∈ L) (hS : ∀ s ∈ S, s ∈ Hinf K)
    (hS' : ∀ h ∈ Hinf K, ∃! s, s ∈ S ∧ s⁻¹ * h ∈ L.fixingSubgroup)
    (a : Om l) (ha : a ∈ Kinf K) (ha1 : ‖a‖ < 1) (β : Om l) :
    ∃ (T : Finset (GQ l)) (e : Om l), (∀ t ∈ T, t ∈ L.fixingSubgroup) ∧ ‖e‖ ≤ 1 ∧
      (∀ n ∈ L.fixingSubgroup, n (∑ t ∈ T, t e) = ∑ t ∈ T, t e) ∧
      (∀ n ∈ L.fixingSubgroup, n (∑ t ∈ T, t (e * β)) = ∑ t ∈ T, t (e * β)) ∧
      ‖a‖ ≤ ‖∑ t ∈ T, t e‖ := by
  classical
  have hNH : L.fixingSubgroup ≤ Hinf K := fun g hg x => hg ⟨x.1, hKL x.2⟩
  haveI : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] {β}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β)
  let E : IntermediateField ℚ_[l] (Om l) :=
    IntermediateField.normalClosure ℚ_[l] (IntermediateField.adjoin ℚ_[l] {β}) (Om l)
  have hβE : β ∈ E := IntermediateField.le_normalClosure _
    (IntermediateField.mem_adjoin_simple_self _ β)
  haveI : FiniteDimensional ℚ_[l] E := inferInstance
  haveI : Normal ℚ_[l] E := inferInstance
  haveI : E.fixingSubgroup.FiniteIndex := by
    haveI := Subgroup.quotient_finite_of_isOpen E.fixingSubgroup E.fixingSubgroup_isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  have hsup : (L ⊔ E).fixingSubgroup = L.fixingSubgroup ⊓ E.fixingSubgroup :=
    IntermediateField.fixingSubgroup_sup
  obtain ⟨T, hT, hT'⟩ := exists_reps L.fixingSubgroup E.fixingSubgroup
  have hst' : ∀ h ∈ Hinf K, ∀ x ∈ L ⊔ E, h x ∈ L ⊔ E := by
    intro h hh
    have : L ⊔ E ≤ (L ⊔ E).comap (h : Om l →ₐ[ℚ_[l]] Om l) := by
      refine sup_le (fun x hx => ?_) (fun x hx => ?_)
      · exact (le_sup_left : L ≤ L ⊔ E) (hst h hh x hx)
      · change h x ∈ L ⊔ E
        have h1 := AlgEquiv.restrictNormal_commutes h E ⟨x, hx⟩
        have h2 : h x ∈ E := by
          have : h x = (h.restrictNormal E ⟨x, hx⟩ : E) := h1.symm
          rw [this]; exact Subtype.property _
        exact (le_sup_right : E ≤ L ⊔ E) h2
    exact fun x hx => this hx
  have huniq : ∀ h ∈ Hinf K, ∃! p : GQ l × GQ l, p ∈ S ×ˢ T ∧
      (p.1 * p.2)⁻¹ * h ∈ (L ⊔ E).fixingSubgroup := by
    intro h hh
    obtain ⟨s, ⟨hs, hsh⟩, hsu⟩ := hS' h hh
    obtain ⟨t, ⟨ht, hth⟩, htu⟩ := hT' _ hsh
    refine ⟨(s, t), ⟨Finset.mem_product.2 ⟨hs, ht⟩, ?_⟩, ?_⟩
    · rw [hsup, mul_inv_rev, mul_assoc]
      exact ⟨L.fixingSubgroup.mul_mem (L.fixingSubgroup.inv_mem (hT t ht)) hsh, hth⟩
    · rintro ⟨s', t'⟩ ⟨hm, hp⟩
      obtain ⟨hs', ht'⟩ := Finset.mem_product.1 hm
      rw [hsup, mul_inv_rev, mul_assoc] at hp
      have h1 : s' = s := hsu s' ⟨hs', by
        have := L.fixingSubgroup.mul_mem (hT t' ht') hp.1
        rwa [mul_inv_cancel_left] at this⟩
      subst h1
      rw [htu t' ⟨ht', hp.2⟩]
  have hinj : Set.InjOn (fun p : GQ l × GQ l => p.1 * p.2) ↑(S ×ˢ T) := by
    intro p hp q hq he
    have hp' := Finset.mem_product.1 (Finset.mem_coe.1 hp)
    refine (huniq (p.1 * p.2) ((Hinf K).mul_mem (hS _ hp'.1) (hNH (hT _ hp'.2)))).unique
      ⟨hp, by simp⟩ ⟨hq, ?_⟩
    have he' : p.1 * p.2 = q.1 * q.2 := he
    rw [he']; simp
  obtain ⟨e, heL, he1, he⟩ := GlobalTheory.T.cyclotomicTower_trace_almost_surjective l K (L ⊔ E)
    ((S ×ˢ T).image fun p => p.1 * p.2) (hKL.trans le_sup_left) hst'
    (by
      intro s hs
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
      have hp' := Finset.mem_product.1 hp
      exact (Hinf K).mul_mem (hS _ hp'.1) (hNH (hT _ hp'.2)))
    (by
      intro h hh
      obtain ⟨p, ⟨hp, hph⟩, hpu⟩ := huniq h hh
      refine ⟨p.1 * p.2, ⟨Finset.mem_image_of_mem _ hp, hph⟩, ?_⟩
      rintro s ⟨hs, hsh⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
      rw [hpu q ⟨hq, hsh⟩])
    a ha ha1
  have hfix : ∀ y ∈ L ⊔ E, ∀ n ∈ L.fixingSubgroup, n (∑ t ∈ T, t y) = ∑ t ∈ T, t y := by
    intro y hy n hnL
    rw [map_sum]
    refine sum_shift L.fixingSubgroup E.fixingSubgroup T hT hT' (fun g => g y) ?_ n hnL
    intro g v hv hv'
    have : v ∈ (L ⊔ E).fixingSubgroup := by rw [hsup]; exact ⟨hv, hv'⟩
    change g (v y) = g y
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 this y hy]
  refine ⟨T, e, hT, he1, hfix e heL,
    hfix _ ((L ⊔ E).mul_mem heL ((le_sup_right : E ≤ L ⊔ E) hβE)), ?_⟩
  rw [Finset.sum_image hinj, Finset.sum_product] at he
  rw [← he]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun s _ => ?_
  rw [← hn s (∑ t ∈ T, t e), map_sum]
  rfl
end GlobalTheory.Cyc.TraceTilt
