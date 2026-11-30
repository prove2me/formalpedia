-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lowest_K_type_positivity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:21.639861+00:00
-- url     : https://prove2.me/submissions/eb1fc307-d69b-4241-9994-3ee934fee33f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_3b.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_exists_highest_weight_unit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) : PositivityFromLowestKType D := by
  intro ha hF
  unfold adm2 at ha
  unfold DiscreteSeriesLowestKTypeFormula at hF
  unfold LowestKTypePositivity
  intro n ε lam hlam H _ _ _ σ hσ h hgap hth X hX x hx
  haveI : FiniteDimensional ℂ (lowKSub ε lam σ) := (ha n ε lam hlam H σ hσ).1.1
  obtain ⟨E, hE⟩ : ∃ E : H →L[ℂ] H, IsOrthProjOnto E (lowKSub ε lam σ) := by
    refine ⟨(lowKSub ε lam σ).starProjection, ?_⟩
    have hr : LinearMap.range ((lowKSub ε lam σ).starProjection : H →ₗ[ℂ] H) = lowKSub ε lam σ := by
      ext z
      simp
    refine ⟨?_, ?_, hr⟩
    · ext z
      rw [ContinuousLinearMap.comp_apply]
      have hm : (lowKSub ε lam σ).starProjection z ∈
          LinearMap.range ((lowKSub ε lam σ).starProjection : H →ₗ[ℂ] H) :=
        LinearMap.mem_range_self _ z
      rw [hr] at hm
      first
        | exact Submodule.starProjection_eq_self_iff.mpr hm
        | simp only [Submodule.starProjection_apply, Submodule.orthogonalProjection_mem_subspace_eq_self]
    · intro a b
      exact Submodule.inner_starProjection_left_eq_right _ a b
  obtain ⟨w, hw⟩ := exists_highest_weight_unit ε lam σ hσ
  have hpos := (hF n ε lam hlam H σ hσ E hE w hw h hgap hth X hX).2
  have hfix : E x = x := by
    obtain ⟨hidem, -, hr⟩ := hE
    rw [← hr] at hx
    obtain ⟨z, rfl⟩ := hx
    have h := congrArg (fun F : H →L[ℂ] H => F z) hidem
    simpa using h
  have key : ⟪x, σ (NormedSpace.exp X) x⟫_ℂ = ⟪x, (E ∘L σ (NormedSpace.exp X) ∘L E) x⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← hE.2.1 x, hfix]
  rw [key]
  have hsym : ∀ a b, ⟪(E ∘L σ (NormedSpace.exp X) ∘L E) a, b⟫_ℂ =
      ⟪a, (E ∘L σ (NormedSpace.exp X) ∘L E) b⟫_ℂ := by
    first
      | exact fun a b => hpos.1.isSymmetric a b
      | exact fun a b => hpos.1 a b
      | exact fun a b => hpos.isSelfAdjoint.isSymmetric a b
      | exact fun a b => hpos.isSymmetric a b
  have hre : 0 ≤ (⟪(E ∘L σ (NormedSpace.exp X) ∘L E) x, x⟫_ℂ).re := by
    first
      | exact hpos.re_inner_nonneg_left x
      | exact hpos.2 x
      | exact (Complex.nonneg_iff.mp (hpos.2 x)).1
      | exact (Complex.nonneg_iff.mp (hpos.inner_nonneg_left x)).1
  have hc : ⟪x, (E ∘L σ (NormedSpace.exp X) ∘L E) x⟫_ℂ =
      ⟪(E ∘L σ (NormedSpace.exp X) ∘L E) x, x⟫_ℂ := (hsym x x).symm
  constructor
  · have hconj : (starRingEnd ℂ) ⟪(E ∘L σ (NormedSpace.exp X) ∘L E) x, x⟫_ℂ =
        ⟪x, (E ∘L σ (NormedSpace.exp X) ∘L E) x⟫_ℂ := inner_conj_symm _ _
    rw [← hc] at hconj
    have him := congrArg Complex.im hconj
    rw [Complex.conj_im] at him
    linarith
  · rw [hc]
    exact hre
end Formalism.MainNotions.BridgeLemma
