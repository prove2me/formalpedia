-- Prove2me | solution 1 for MassDataLevelSSteps.LatTop.isOpen_latLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:09.955866+00:00
-- url     : https://prove2.me/submissions/d752ad59-b0b6-4430-a7d9-53fbc2772f94

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Theorems.hex_a0.hex_6b.Thm_MassDataLevelSSteps_LatTop_intCast_ne_zero_Fv
import Theorems.hex_58.hex_4a.Thm_MassDataLevelSSteps_LatTop_exists_common_mult
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ec.hex_0d.Thm_MassDataLevelSSteps_LatTop_ratV_zsmul_single
import Theorems.hex_df.hex_f8.Thm_MassDataLevelSSteps_LatTop_smul_mem_latLoc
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
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
namespace MassDataLevelSSteps.LatTop
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E))
    (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤) :
    IsOpen (latLoc (E := E) v (L : Set (Fin n → E)) : Set (Fin n → Fv F v ⊗[F] E)) := by
  classical
  set M := latLoc (E := E) v (L : Set (Fin n → E))
  let b := Module.finBasis F E
  let Bt := Algebra.TensorProduct.basis (Fv F v) b
  obtain ⟨N, hN0, hNmem⟩ := exists_common_mult L hL
    (fun q : Fin n × Fin (Module.finrank F E) => (Pi.single q.1 (b q.2) : Fin n → E))
  have hNv : (N : Fv F v) ≠ 0 := intCast_ne_zero_Fv v hN0
  have hsingle : ∀ j k, (N : Fv F v) • (Pi.single j (Bt k) : Fin n → Fv F v ⊗[F] E) ∈ M := by
    intro j k
    rw [Algebra.TensorProduct.basis_apply, ← ratV_zsmul_single v N j (b k)]
    exact Submodule.subset_span ⟨_, hNmem (j, k), rfl⟩
  have hcoord : ∀ j (z : Fv F v ⊗[F] E), (∀ k, Bt.repr z k ∈ v.adicCompletionIntegers F) →
      (N : Fv F v) • (Pi.single j z : Fin n → Fv F v ⊗[F] E) ∈ M := by
    intro j z hz
    have hrep : (N : Fv F v) • (Pi.single j z : Fin n → Fv F v ⊗[F] E) =
        ∑ k, Bt.repr z k • ((N : Fv F v) • (Pi.single j (Bt k) : Fin n → Fv F v ⊗[F] E)) := by
      funext i
      by_cases h : i = j
      · subst h
        simp only [Pi.smul_apply, Finset.sum_apply, Pi.single_eq_same]
        conv_lhs => rw [← Bt.sum_repr z]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_comm]
      · simp [Pi.single_eq_of_ne h]
    rw [hrep]
    exact Submodule.sum_mem _ fun k _ => smul_mem_latLoc v _ (hz k) (hsingle j k)
  let U : Set (Fin n → Fv F v ⊗[F] E) := {y | ∀ j k, Bt.repr (y j) k ∈ v.adicCompletionIntegers F}
  have hUo : IsOpen U := by
    have e : U = ⋂ j, ⋂ k, (fun y : Fin n → Fv F v ⊗[F] E => Bt.coord k (y j)) ⁻¹'
        (v.adicCompletionIntegers F : Set (Fv F v)) := by
      ext y
      simp [U, Module.Basis.coord_apply]
    rw [e]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
      (Valued.isOpen_valuationSubring _).preimage
        ((IsModuleTopology.continuous_of_linearMap (Bt.coord k)).comp (continuous_apply j))
  have hUM : ∀ y ∈ U, (N : Fv F v) • y ∈ M := by
    intro y hy
    rw [← Finset.univ_sum_single y, Finset.smul_sum]
    exact Submodule.sum_mem _ fun j _ => hcoord j (y j) (hy j)
  let W : Set (Fin n → Fv F v ⊗[F] E) := {y | (N : Fv F v)⁻¹ • y ∈ U}
  have hWo : IsOpen W := hUo.preimage (continuous_const_smul _)
  have hW0 : (0 : Fin n → Fv F v ⊗[F] E) ∈ W := by
    show (N : Fv F v)⁻¹ • (0 : Fin n → Fv F v ⊗[F] E) ∈ U
    rw [smul_zero]
    intro j k
    simp
  have hWM : W ⊆ M := by
    intro y hy
    have h := hUM _ hy
    rwa [smul_smul, mul_inv_cancel₀ hNv, one_smul] at h
  exact M.toAddSubgroup.isOpen_of_mem_nhds (Filter.mem_of_superset (hWo.mem_nhds hW0) hWM)
end MassDataLevelSSteps.LatTop
