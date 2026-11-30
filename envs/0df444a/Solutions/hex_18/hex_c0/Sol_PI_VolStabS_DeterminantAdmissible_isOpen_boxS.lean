-- Prove2me | solution 1 for PI.VolStabS.DeterminantAdmissible.isOpen_boxS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:10.342768+00:00
-- url     : https://prove2.me/submissions/4b857760-4697-459a-8bf8-d224d9dc8e7e

import Mathlib
import Definitions.hex_3d.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmA
import Definitions.hex_91.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DetAdmB
import Theorems.hex_fe.hex_6e.Thm_PI_VolStabS_DeterminantAdmissible_boxS_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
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


section
noncomputable section
namespace PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
section Boxes
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
private theorem isOpen_isCompact_restrictedProduct_box {κ : Type*} {R : κ → Type*} [∀ i, TopologicalSpace (R i)]
    {A : ∀ i, Set (R i)} (hA : ∀ i, IsOpen (A i)) (D : ∀ i, Set (R i))
    (hDo : ∀ i, IsOpen (D i)) (hDc : ∀ i, IsCompact (D i))
    (hcof : ∀ᶠ i in cofinite, D i = A i) :
    IsOpen {f : Πʳ i, [R i, A i] | ∀ i, f i ∈ D i} ∧
      IsCompact {f : Πʳ i, [R i, A i] | ∀ i, f i ∈ D i} := by
  set S : Set κ := {i | D i = A i} with hSdef
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.2 hcof
  have hfin : Sᶜ.Finite := mem_cofinite.1 hcof
  have himg : {f : Πʳ i, [R i, A i] | ∀ i, f i ∈ D i} =
      RestrictedProduct.inclusion R A hS ''
        (((↑) : Πʳ i, [R i, A i]_[𝓟 S] → Π i, R i) ⁻¹' (univ.pi D)) := by
    ext f
    constructor
    · intro hf
      refine ⟨⟨fun i => f i, ?_⟩, ?_, ?_⟩
      · exact eventually_principal.2 fun i hi => by
          have h : D i = A i := hi
          show f i ∈ A i
          rw [← h]
          exact hf i
      · intro i _
        exact hf i
      · rfl
    · rintro ⟨g, hg, rfl⟩ i
      exact hg i (mem_univ i)
  rw [himg]
  constructor
  · refine (RestrictedProduct.isOpenEmbedding_inclusion_principal hA hS).isOpenMap _ ?_
    have h : (((↑) : Πʳ i, [R i, A i]_[𝓟 S] → Π i, R i) ⁻¹' (univ.pi D)) =
        ((↑) : Πʳ i, [R i, A i]_[𝓟 S] → Π i, R i) ⁻¹' (Sᶜ.pi D) := by
      ext g
      simp only [mem_preimage, Set.mem_pi]
      refine ⟨fun h i _ => h i (mem_univ i), fun h i _ => ?_⟩
      by_cases hi : i ∈ S
      · have h' : D i = A i := hi
        rw [h']
        exact g.2 hi
      · exact h i hi
    rw [h]
    exact (isOpen_set_pi hfin fun i _ => hDo i).preimage RestrictedProduct.continuous_coe
  · refine IsCompact.image ?_ (RestrictedProduct.continuous_inclusion hS)
    refine (RestrictedProduct.isEmbedding_coe_of_principal.isCompact_preimage_iff ?_).2
      (isCompact_univ_pi hDc)
    rw [RestrictedProduct.range_coe_principal]
    intro g hg i hi
    have h : D i = A i := hi
    rw [← h]
    exact hg i (mem_univ i)
end Boxes
end PI.VolStabS.DeterminantAdmissible
end
end

set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.DeterminantAdmissible
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Topology Filter Set
  MeasurableSpace
open scoped TensorProduct ENNReal RestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
namespace PI.VolStabS.DeterminantAdmissible
theorem _root_.solution {D : ι → ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)} (hD : IsBoxD D) :
    IsOpen (boxS D) := by
  rw [boxS_eq]
  exact isOpen_set_pi finite_univ fun c _ => (isOpen_isCompact_restrictedProduct_box
    (fun v => Valued.isOpen_valuationSubring _) (D c) (fun v => (hD.1 c v).1.isOpen)
    (fun v => (hD.1 c v).2) (hD.2.mono fun v h => h c)).1
end PI.VolStabS.DeterminantAdmissible
