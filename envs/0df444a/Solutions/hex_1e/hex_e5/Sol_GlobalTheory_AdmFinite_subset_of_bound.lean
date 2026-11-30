-- Prove2me | solution 1 for GlobalTheory.AdmFinite.subset_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:52:51.236356+00:00
-- url     : https://prove2.me/submissions/3b9360a5-2ef8-422c-98eb-305421959e03

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb
import Theorems.hex_54.hex_f2.Thm_GlobalTheory_AdmFinite_mem_range_of_bound
import Theorems.hex_d2.hex_aa.Thm_GlobalTheory_AdmFinite_toAmb_coefH1_eq_coefAmb_toAmb
import Theorems.hex_2a.hex_91.Thm_GlobalTheory_AdmFinite_tensAmb_lTensor
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e0.hex_68.Thm_GlobalTheory_AdmLoc_toAmb_injective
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
open GlobalTheory GlobalTheory.AdmFinite
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped LaurentSeries PowerSeries
open ReciprocityTheory.Def (Z1 B1 H1)
variable {G : Type} [Group G] [TopologicalSpace G] {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V : Type} [AddCommGroup V] [Module LL V]
    [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V]
    (L : Lattice (O := O) ρ) (χ : G →* Oˣ)
namespace GlobalTheory.AdmFinite
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] {lam : O} (hl : Irreducible lam)
    [Module.Free O (H1tw L χ)] [Module.Finite O (H1tw L χ)] {F C : Submodule O (H1tw L χ)} (h : IsCompl F C)
    (hT : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], TensIso L χ X)
    (A : ∀ (X : Type) [AddCommGroup X] [Module O X], Set (H1 (twCoef (latRep L) χ X) ⊤))
    (hmap : ∀ (X X' : Type) [AddCommGroup X] [Module O X] [Finite X] [AddCommGroup X'] [Module O X'] [Finite X']
      (f : X →ₗ[O] X') (c : H1 (twCoef (latRep L) χ X) ⊤), (c ∈ A X → coefH1 (latRep L) χ f c ∈ A X') ∧
        (Function.Injective f → coefH1 (latRep L) χ f c ∈ A X' → c ∈ A X))
    (hsub : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      ∃ B : Submodule O (H1 (twCoef (latRep L) χ X) ⊤), A X = B)
    (hF : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X],
      (((LinearMap.range ((tensAmb L χ X).comp (F.subtype.rTensor X))).comap
        (toAmb (twCoef (latRep L) χ X)) : Submodule O _) : Set _) ⊆ A X)
    (hk : ∀ (s : ℕ) (c : Fin s → H1 (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})) ⊤),
      (∀ a, c a ∈ A _) → IndepMod lam c → s ≤ Module.finrank O F)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] :
    A X = (((LinearMap.range ((tensAmb L χ X).comp (F.subtype.rTensor X))).comap
        (toAmb (twCoef (latRep L) χ X)) : Submodule O _) : Set _) := by
  refine Set.Subset.antisymm (fun c hc => ?_) (hF X)
  have hex : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X] (y : H1tw L χ ⊗[O] X),
      ∃ c, toAmb (twCoef (latRep L) χ X) c = tensAmb L χ X y := fun X _ _ _ y => by
    have h1 := LinearMap.mem_range_self (tensAmb L χ X) y
    rw [(hT X).2] at h1
    exact h1
  have h1 := LinearMap.mem_range_self (toAmb (twCoef (latRep L) χ X)) c
  rw [← (hT X).2] at h1
  obtain ⟨y, hy⟩ := h1
  obtain ⟨y', hy'⟩ := mem_range_of_bound hl h
    (fun X _ _ => {y | ∃ c ∈ A X, toAmb (twCoef (latRep L) χ X) c = tensAmb L χ X y})
    (fun X X' _ _ _ _ _ _ f y => ⟨fun ⟨c, hc, e⟩ => ⟨_, (hmap X X' f c).1 hc, by
        rw [toAmb_coefH1_eq_coefAmb_toAmb, tensAmb_lTensor, e]⟩, fun hf ⟨c', hc', e⟩ => by
        obtain ⟨c, e'⟩ := hex X y
        refine ⟨c, (hmap X X' f c).2 hf ?_, e'⟩
        rwa [toAmb_injective _ (show toAmb (twCoef (latRep L) χ X') (coefH1 (latRep L) χ f c) =
            toAmb (twCoef (latRep L) χ X') c' by
          rw [toAmb_coefH1_eq_coefAmb_toAmb, e, tensAmb_lTensor, e'])]⟩)
    (fun X _ _ _ y ⟨c, hc, e⟩ y' ⟨c', hc', e'⟩ => ⟨c - c', by
        obtain ⟨B, hB⟩ := hsub X
        rw [hB] at hc hc' ⊢
        exact B.sub_mem hc hc', by rw [map_sub, map_sub, e, e']⟩)
    (fun X _ _ _ y => by
      obtain ⟨c, e⟩ := hex X (F.subtype.rTensor X y)
      exact ⟨c, hF X ⟨y, e.symm⟩, e⟩)
    (fun hfin s y hy hind => by
      choose c hc e using hy
      refine hk s c hc fun x hx => hind x ((hT _).1 ?_)
      have h2 := congrArg (toAmb (twCoef (latRep L) χ (O ⧸ Ideal.span {lam}))) hx
      simp only [map_sum, map_smul, e, map_zero] at h2
      simp only [map_sum, map_smul, map_zero, h2])
    X y ⟨c, hc, hy.symm⟩
  exact ⟨y', by rw [LinearMap.comp_apply, hy', hy]⟩
end GlobalTheory.AdmFinite
