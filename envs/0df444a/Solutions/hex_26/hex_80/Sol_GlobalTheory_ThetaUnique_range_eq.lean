-- Prove2me | solution 1 for GlobalTheory.ThetaUnique.range_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:37:52.96662+00:00
-- url     : https://prove2.me/submissions/93528b61-5e36-4634-b460-e81027329bb7

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_a4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeriesStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirstStatement
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinimalKTypeSecondMemberStatement
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEqStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPairStatement
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestLeastDegreeMirror
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_3b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegreeStatement
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembersStatement
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescendsStatement
import Definitions.hex_56.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairingStatement
import Definitions.hex_91.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceFockDsUniqueness
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_cb.hex_09.Thm_GlobalTheory_PairingTensor_contrL_tmul
import Theorems.hex_9b.hex_4a.Thm_GlobalTheory_PairingTensor_contrR_tmul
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
attribute [local simp] GlobalTheory.PairingTensor.contrL_tmul
attribute [local simp] GlobalTheory.PairingTensor.contrR_tmul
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnique
variable {p q r s : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {a₁ : Mat p q →ₗ[ℂ] Module.End ℂ V} {a₂ : Mat r s →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.ThetaUnique
theorem _root_.solution (M₁ : GKMod p q) (hI : IrrGK M₁) (M₂ B : GKMod r s) (hB : IrrGK B) {Φ : V}
    (key : ∀ (M : GKMod r s) (f : V →ₗ[ℂ] M₁.V ⊗[ℂ] M.V),
      (∀ Z, f ∘ₗ a₁ Z = TensorProduct.map (M₁.act Z) LinearMap.id ∘ₗ f) →
      (∀ Z, f ∘ₗ a₂ Z = TensorProduct.map LinearMap.id (M.act Z) ∘ₗ f) → f Φ = 0 → f = 0)
    (f : V →ₗ[ℂ] M₁.V ⊗[ℂ] M₂.V)
    (hf₁ : ∀ Z, f ∘ₗ a₁ Z = TensorProduct.map (M₁.act Z) LinearMap.id ∘ₗ f)
    (hf₂ : ∀ Z, f ∘ₗ a₂ Z = TensorProduct.map LinearMap.id (M₂.act Z) ∘ₗ f)
    (e : B.V →ₗ[ℂ] M₂.V) (he : ∀ Z x, e (B.act Z x) = M₂.act Z (e x))
    {v : M₁.V} (hv : v ≠ 0) {v' : B.V} (hv' : v' ≠ 0) (hΦ : f Φ = v ⊗ₜ e v') :
    LinearMap.range f =
      LinearMap.range (TensorProduct.map LinearMap.id (LinearMap.range e).subtype) := by
  have hN : ∀ Z, ∀ y ∈ LinearMap.range e, M₂.act Z y ∈ LinearMap.range e := by
    rintro Z _ ⟨x, rfl⟩; exact ⟨_, he Z x⟩
  apply le_antisymm
  · have h0 := key (quotMod M₂ _ hN) (LinearMap.lTensor M₁.V (LinearMap.range e).mkQ ∘ₗ f)
      (fun Z => by
        rw [LinearMap.comp_assoc, hf₁, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
        congr 1
        ext x y; rfl)
      (fun Z => by
        rw [LinearMap.comp_assoc, hf₂, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
        congr 1
        ext x y; rfl)
      (by
        have : (LinearMap.range e).mkQ (e v') = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self e v')
        rw [LinearMap.comp_apply, hΦ]
        change (v ⊗ₜ[ℂ] (LinearMap.range e).mkQ (e v')) = 0
        rw [this, TensorProduct.tmul_zero])
    rintro _ ⟨P, rfl⟩
    have h1 : f P ∈ LinearMap.ker (LinearMap.lTensor M₁.V (LinearMap.range e).mkQ) :=
      LinearMap.congr_fun h0 P
    rw [lTensor_mkQ] at h1
    exact h1
  · have s1 : ∀ x : M₁.V, x ⊗ₜ[ℂ] e v' ∈ LinearMap.range f := by
      rcases hI.2 ((LinearMap.range f).comap ((TensorProduct.mk ℂ M₁.V M₂.V).flip (e v')))
        (by
          rintro Z x ⟨P, hP⟩
          refine ⟨a₁ Z P, ?_⟩
          have := LinearMap.congr_fun (hf₁ Z) P
          simp only [LinearMap.comp_apply] at this
          rw [this, hP]; simp) with h | h
      · exact absurd ((Submodule.eq_bot_iff _).1 h v ⟨Φ, hΦ⟩) hv
      · intro x; exact (Submodule.eq_top_iff'.1 h x :)
    have s2 : ∀ (x : M₁.V) (y : B.V), x ⊗ₜ[ℂ] e y ∈ LinearMap.range f := by
      intro x
      rcases hB.2 ((LinearMap.range f).comap (TensorProduct.mk ℂ M₁.V M₂.V x ∘ₗ e))
        (by
          rintro Z y ⟨P, hP⟩
          refine ⟨a₂ Z P, ?_⟩
          have := LinearMap.congr_fun (hf₂ Z) P
          simp only [LinearMap.comp_apply] at this
          rw [this, hP]; simp [he]) with h | h
      · exact absurd ((Submodule.eq_bot_iff _).1 h v' (s1 x)) hv'
      · intro y; exact (Submodule.eq_top_iff'.1 h y :)
    rintro _ ⟨z, rfl⟩
    induction z with
    | zero => simp
    | tmul x y => obtain ⟨_, y, rfl⟩ := y; exact s2 x y
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
end GlobalTheory.ThetaUnique
