-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.span_inf_span_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:35:05.712177+00:00
-- url     : https://prove2.me/submissions/4535fba7-e7ca-44ad-9afd-18693c63fd64

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_f9.hex_db.Thm_Formalism_BasicNotions_FBC_range_liftBaseChange
import Theorems.hex_b8.hex_3e.Thm_Formalism_BasicNotions_FBC_liftBaseChange_injective_top
import Theorems.hex_ad.hex_9c.Thm_Formalism_BasicNotions_FBC_li_tower
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
variable {A K O Kf V W ι : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing O] [Algebra A O] [Field Kf] [Algebra O Kf] [Algebra K Kf]
    [Algebra A Kf] [IsScalarTower A O Kf] [IsScalarTower A K Kf]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W] [Module K W] [IsScalarTower K Kf W]
    [Module A W] [IsScalarTower A O W] [IsScalarTower A K W] [IsScalarTower A Kf W]
namespace Formalism.BasicNotions.FBC
theorem _root_.solution [Module.Flat A O]
    (hO : Function.Injective (algebraMap O Kf)) (φ : V →ₗ[K] W) (b : Basis ι K V)
    (hb : LinearIndependent Kf (φ ∘ b)) (L : Submodule A V) (U : Submodule K V) :
    Submodule.span O (φ '' (L : Set V)) ⊓ (Submodule.span Kf (φ '' (U : Set V))).restrictScalars O =
      Submodule.span O (φ '' ((L ⊓ U.restrictScalars A : Submodule A V) : Set V)) := by
  apply le_antisymm
  · rintro z ⟨hz1, hz2⟩
    set S := Submodule.span Kf (φ '' (U : Set V)) with hS
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
    let bU := Basis.ofVectorSpace K U
    let bC := Basis.ofVectorSpace K C
    have hsum : LinearIndependent K (Sum.elim (fun i => (bU i : V)) (fun i => (bC i : V))) := by
      apply LinearIndependent.sum_type
      · exact bU.linearIndependent.map' U.subtype U.ker_subtype
      · exact bC.linearIndependent.map' C.subtype C.ker_subtype
      · refine hC.disjoint.mono ?_ ?_
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bU i).2
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bC i).2
    have hsumKf := li_tower φ b hb _ hsum
    have hSle : S ≤ Submodule.span Kf (Set.range (fun i => φ (bU i : V))) := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span K (Set.range (fun i => (bU i : V))) := by
        have h1 : (⟨x, hx⟩ : U) ∈ Submodule.span K (Set.range bU) := by rw [bU.span_eq]; trivial
        have h2 := Submodule.mem_map_of_mem (f := U.subtype) h1
        rw [Submodule.map_span, ← Set.range_comp] at h2
        exact h2
      have key : ∀ y ∈ Submodule.span K (Set.range (fun i => (bU i : V))),
          φ y ∈ Submodule.span Kf (Set.range (fun i => φ (bU i : V))) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
        | zero => simp
        | add y y' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
        | smul k y _ h =>
          rw [map_smul, ← IsScalarTower.algebraMap_smul Kf k (φ y)]
          exact Submodule.smul_mem _ _ h
      exact key x hx'
    have hdisj : Disjoint (Submodule.span Kf (Set.range (fun i => φ (bC i : V)))) S := by
      have := hsumKf.disjoint_span_image (s := Set.range Sum.inr) (t := Set.range Sum.inl) (by
        rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; cases hj)
      rw [← Set.range_comp, ← Set.range_comp] at this
      exact this.mono_right hSle
    let bq : Basis _ K (V ⧸ U) := bC.map (Submodule.quotientEquivOfIsCompl U C hC).symm
    let φq : V ⧸ U →ₗ[K] W ⧸ S := U.liftQ ((S.mkQ.restrictScalars K) ∘ₗ φ) (fun x hx => by
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨x, hx, rfl⟩))
    have hbq : LinearIndependent Kf (φq ∘ bq) := by
      have h1 : LinearIndependent Kf (fun i => φ (bC i : V)) := hsumKf.comp Sum.inr Sum.inr_injective
      have h2 := h1.map (f := S.mkQ) (by rw [Submodule.ker_mkQ]; exact hdisj)
      have h3 : (φq ∘ bq) = S.mkQ ∘ fun i => φ (bC i : V) := by
        ext i
        simp [φq, bq]
      rw [h3]
      exact h2
    have hΞ := liftBaseChange_injective_top (A := A) hO φq bq hbq
    have hr := range_liftBaseChange O ((φ.restrictScalars A) ∘ₗ L.subtype)
    have hz1' : z ∈ LinearMap.range (((φ.restrictScalars A) ∘ₗ L.subtype).liftBaseChange O) := by
      have hset : Set.range ⇑((φ.restrictScalars A) ∘ₗ L.subtype) = φ '' (L : Set V) := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      rw [hr, hset]
      exact hz1
    obtain ⟨t, rfl⟩ := hz1'
    let f : ↥L →ₗ[A] V ⧸ U := (U.mkQ.restrictScalars A) ∘ₗ L.subtype
    have hcomm : ∀ t, ((φq.restrictScalars A).liftBaseChange O) (f.lTensor O t) =
        S.mkQ ((((φ.restrictScalars A) ∘ₗ L.subtype).liftBaseChange O) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul c x => simp [f, φq]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h0 : f.lTensor O t = 0 := by
      apply hΞ
      rw [hcomm, map_zero]
      exact (Submodule.Quotient.mk_eq_zero S).2 hz2
    obtain ⟨s, rfl⟩ := (Module.Flat.lTensor_exact O (LinearMap.exact_subtype_ker_map f) t).1 h0
    have hc2 : ∀ s, (((φ.restrictScalars A) ∘ₗ L.subtype).liftBaseChange O) ((LinearMap.ker f).subtype.lTensor O s) =
        (((φ.restrictScalars A) ∘ₗ L.subtype ∘ₗ (LinearMap.ker f).subtype).liftBaseChange O) s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul c x => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hc2]
    have hmem : (((φ.restrictScalars A) ∘ₗ L.subtype ∘ₗ (LinearMap.ker f).subtype).liftBaseChange O) s ∈
        LinearMap.range (((φ.restrictScalars A) ∘ₗ L.subtype ∘ₗ (LinearMap.ker f).subtype).liftBaseChange O) := ⟨s, rfl⟩
    rw [range_liftBaseChange] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨x, rfl⟩
    refine ⟨x.1.1, ⟨x.1.2, ?_⟩, rfl⟩
    have := x.2
    rw [LinearMap.mem_ker] at this
    exact (Submodule.Quotient.mk_eq_zero U).1 this
  · rw [Submodule.span_le]
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨x, hx1, rfl⟩, Submodule.subset_span ⟨x, hx2, rfl⟩⟩
end Formalism.BasicNotions.FBC
