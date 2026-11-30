-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.avg_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:22:57.554104+00:00
-- url     : https://prove2.me/submissions/3f5f7ccb-5e56-4c09-a862-1689f0fdccee

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_29.hex_e3.Thm_Formalism_MainNotions_BridgeCSchur_schur_orth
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
open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.MainNotions.BridgeCSchur
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {μ : Measure G} {ρ : G → (V →L[ℂ] V)}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ] [Nontrivial V]
    (h1 : ρ 1 = 1) (hm : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hc : ∀ v, Continuous fun g => ρ g v)
    (hirr : ∀ S : Submodule ℂ V, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ d : ℝ, 0 < d ∧ ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (T : V →ₗ[ℂ] W) (u : V),
      Integrable (fun κ => ‖T (ρ κ u)‖ ^ 2) μ ∧
      ∫ κ, ‖T (ρ κ u)‖ ^ 2 ∂μ = ‖u‖ ^ 2 / d * ∑ j, ‖T (stdOrthonormalBasis ℂ V j)‖ ^ 2 := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have hsq : SqRep μ ρ :=
    { one := h1, mul := hm, iso := hiso, cont := hc
      sq := fun v w => by
        refine MemLp.of_bound ((continuous_const.inner (hc v)).aestronglyMeasurable) (‖w‖ * ‖v‖) ?_
        exact Filter.Eventually.of_forall fun g => by
          have := norm_inner_le_norm (𝕜 := ℂ) w (ρ g v)
          rwa [hiso] at this }
  obtain ⟨d, hd, hS⟩ := schur_orth hsq (fun S _ hst => hirr S hst)
  refine ⟨d, hd, ?_⟩
  intro W _ _ T u
  set e := stdOrthonormalBasis ℂ V with he
  have hexp : ∀ κ, ((‖T (ρ κ u)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ j', (⟪e j', ρ κ u⟫_ℂ * star ⟪e j, ρ κ u⟫_ℂ) * ⟪T (e j), T (e j')⟫_ℂ := by
    intro κ
    have h0 : ρ κ u = ∑ j, ⟪e j, ρ κ u⟫_ℂ • e j := (e.sum_repr' (ρ κ u)).symm
    have h2 : T (ρ κ u) = ∑ j, ⟪e j, ρ κ u⟫_ℂ • T (e j) := by
      conv_lhs => rw [h0]
      simp [map_sum]
    have h3 : ((‖T (ρ κ u)‖ ^ 2 : ℝ) : ℂ) = ⟪T (ρ κ u), T (ρ κ u)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h3, h2, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [RCLike.star_def]
    ring
  have hint : ∀ j j', Integrable (fun κ => (⟪e j', ρ κ u⟫_ℂ * star ⟪e j, ρ κ u⟫_ℂ) * ⟪T (e j), T (e j')⟫_ℂ) μ :=
    fun j j' => ((hS u (e j') u (e j)).1).mul_const _
  have hintC : Integrable (fun κ => ((‖T (ρ κ u)‖ ^ 2 : ℝ) : ℂ)) μ := by
    have : (fun κ => ((‖T (ρ κ u)‖ ^ 2 : ℝ) : ℂ)) = fun κ =>
        ∑ j, ∑ j', (⟪e j', ρ κ u⟫_ℂ * star ⟪e j, ρ κ u⟫_ℂ) * ⟪T (e j), T (e j')⟫_ℂ := funext hexp
    rw [this]
    exact integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun j' _ => hint j j'
  have hintR : Integrable (fun κ => ‖T (ρ κ u)‖ ^ 2) μ := by
    refine (hintC.re).congr ?_
    exact Filter.Eventually.of_forall fun κ => Complex.ofReal_re _
  refine ⟨hintR, ?_⟩
  have hC : ((∫ κ, ‖T (ρ κ u)‖ ^ 2 ∂μ : ℝ) : ℂ) = ((‖u‖ ^ 2 / d * ∑ j, ‖T (e j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun j' _ => hint j j']
    have hj : ∀ j, ∫ κ, ∑ j', (⟪e j', ρ κ u⟫_ℂ * star ⟪e j, ρ κ u⟫_ℂ) * ⟪T (e j), T (e j')⟫_ℂ ∂μ =
        ((‖u‖ ^ 2 / d * ‖T (e j)‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [integral_finset_sum _ fun j' _ => hint j j']
      have hjj : ∀ j', ∫ κ, (⟪e j', ρ κ u⟫_ℂ * star ⟪e j, ρ κ u⟫_ℂ) * ⟪T (e j), T (e j')⟫_ℂ ∂μ =
          (⟪u, u⟫_ℂ * ⟪e j', e j⟫_ℂ / (d : ℂ)) * ⟪T (e j), T (e j')⟫_ℂ := by
        intro j'
        rw [integral_mul_const, (hS u (e j') u (e j)).2]
      simp_rw [hjj]
      rw [Finset.sum_eq_single j]
      · have e1 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have e2 : ⟪T (e j), T (e j)⟫_ℂ = ((‖T (e j)‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [orthonormal_iff_ite.1 e.orthonormal j j, if_pos rfl, e1, e2]
        push_cast
        ring
      · intro j' _ hne
        rw [orthonormal_iff_ite.1 e.orthonormal j' j, if_neg hne]
        simp
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hj]
    push_cast
    rw [Finset.mul_sum]
  exact_mod_cast hC
end Formalism.MainNotions.LowestKTypeMultiplicity
