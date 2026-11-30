-- Prove2me | solution 1 for GlobalTheory.Pass.FinDesc.split_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:31.247338+00:00
-- url     : https://prove2.me/submissions/fcb59d37-a70f-4607-b8ad-8f7dbdad2523

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Theorems.hex_ba.hex_f5.Thm_GlobalTheory_Pass_FinDesc_actVB_tmul
import Theorems.hex_b7.hex_5d.Thm_GlobalTheory_Pass_FinDesc_split_of_crys
import Theorems.hex_c2.hex_9c.Thm_GlobalTheory_Pass_FinDesc_cocycle_of_inj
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
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.FinDesc
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module TensorProduct GlobalTheory.Pass
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL]
namespace GlobalTheory.Pass.FinDesc
theorem _root_.solution
    (hcl : ∀ (A₀ A₁ A₂ : GRep G Qp LL O) (ι : A₀.V →ₗ[LL] A₁.V) (π : A₁.V →ₗ[LL] A₂.V),
      (∀ g x, ι (A₀.ρ g x) = A₁.ρ g (ι x)) → (∀ g x, π (A₁.ρ g x) = A₂.ρ g (π x)) → Function.Injective ι →
      Function.Surjective π → LinearMap.range ι = LinearMap.ker π → IsCrys PD A₁.ρ →
      IsCrys PD A₀.ρ ∧ IsCrys PD A₂.ρ)
    (A W : GRep G Qp LL O) (j : W.V →ₗ[LL] A.V) (hj : Function.Injective j)
    (he : ∀ g v, j (W.ρ g v) = A.ρ g (j v)) (hA : IsCrys PD A.ρ) (x : A.V) (f : G → W.V)
    (hf : ∀ g, j (f g) = A.ρ g x - x) :
    ∃ y : W.V ⊗[Qp] B, ∀ g, f g ⊗ₜ[Qp] (1 : B) = actVB PD W.ρ g y - y := by
  by_cases hx : x ∈ LinearMap.range j
  · obtain ⟨w, rfl⟩ := hx
    refine ⟨w ⊗ₜ[Qp] (1 : B), fun g => ?_⟩
    have : f g = W.ρ g w - w := hj (by rw [hf, map_sub, he])
    rw [this, actVB_tmul, map_one, sub_tmul]
  obtain ⟨hc, hz⟩ := cocycle_of_inj A W j hj he x f hf
  let u : (W.V × LL) →ₗ[LL] A.V := j.coprod (LinearMap.toSpanSingleton LL A.V x)
  have hu : ∀ g z, u (extRep W.ρ f hz g z) = A.ρ g (u z) := by
    intro g z
    simp [u, extRep_apply, he, hf, smul_sub]
    abel
  have hui : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, c⟩ h
    have h' : j w + c • x = 0 := by simpa [u] using h
    have hc0 : c = 0 := by
      by_contra hne
      apply hx
      refine ⟨-(c⁻¹ • w), ?_⟩
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left h', smul_neg, neg_neg, inv_smul_smul₀ hne]
    subst hc0
    rw [zero_smul, add_zero, map_eq_zero_iff j hj] at h'
    subst h'
    rfl
  have hS : ∀ g, LinearMap.range u ≤ (LinearMap.range u).comap (A.ρ g) := by
    rintro g _ ⟨z, rfl⟩
    exact ⟨_, hu g z⟩
  have h1 := (hcl (extG W f hz hc) A (quotG A _ hS) u (LinearMap.range u).mkQ hu (fun g z => rfl) hui
    (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _).symm hA).1
  have ei : ∀ g z, LinearMap.inl LL W.V LL (W.ρ g z) = extRep W.ρ f hz g (LinearMap.inl LL W.V LL z) := by
    intro g z; simp [extRep_apply]
  have er : LinearMap.range (LinearMap.inl LL W.V LL) = LinearMap.ker (LinearMap.snd LL W.V LL) :=
    (LinearMap.ker_snd LL W.V LL).symm
  have es : Function.Surjective (LinearMap.snd LL W.V LL) := LinearMap.snd_surjective
  have h2 := hcl W (extG W f hz hc) (trivG G Qp LL O) (LinearMap.inl LL W.V LL) (LinearMap.snd LL W.V LL)
    ei
    (fun g z => rfl) LinearMap.inl_injective es er h1
  exact split_of_crys PD W.ρ f hz h2.1 h1 h2.2
end GlobalTheory.Pass.FinDesc
