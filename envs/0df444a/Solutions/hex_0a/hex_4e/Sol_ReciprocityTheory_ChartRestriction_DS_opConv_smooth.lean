-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.opConv_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:44:13.543996+00:00
-- url     : https://prove2.me/submissions/0a24a8e6-9f46-4fa9-9d98-7f8b5db5f29a

import Definitions.hex_fe.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryA
import Definitions.hex_7e.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ArbitraryB
import Theorems.hex_2e.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_arb_umat_inv
import Theorems.hex_e5.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_arb_locInt
import Theorems.hex_e3.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_arb_param_integral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_c1.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_arb_exists_umat
import Theorems.hex_49.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_opConv_translate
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
open Finset Matrix MeasureTheory
open scoped ContDiff Convolution
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_14
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] arbMS
attribute [local instance] ReciprocityTheory.ChartRestriction.DS._p2m_local_instance_ef96f89a93_64
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (w : H) {α : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hα : ContDiff ℝ ∞ α) (hαc : HasCompactSupport α) : IsSmoothVecU ε σ (opConv ε σ α w) := by
  unfold IsSmoothVecU S7.SmoothOnGV
  intro g₀ _
  set K₀ : Set (Matrix (Fin n) (Fin n) ℂ) :=
    (fun p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ => p.1 * p.2) ''
      (Metric.closedBall g₀ 1 ×ˢ tsupport α) with hK₀
  have hK₀c : IsCompact K₀ :=
    ((isCompact_closedBall g₀ 1).prod hαc.isCompact).image (continuous_fst.matrix_mul continuous_snd)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ K₀ ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK₀c.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let χ : ContDiffBump (0 : Matrix (Fin n) (Fin n) ℂ) := ⟨R, R + 1, hR0, by linarith⟩
  let Ψ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ :=
    fun p y => (χ y : ℂ) * α (arbSharp ε p * y)
  have hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ) := by
    apply ContDiff.mul
    · exact Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_snd)
    · exact hα.comp
        (((arbMulB n).contDiff.comp ((arbSharp ε).contDiff.comp contDiff_fst)).clm_apply contDiff_snd)
  have key : ContDiff ℝ ∞ (fun p => ∫ y, Ψ p y • σ y w
      ∂((Formalism.REAL.muG ε).map (fun y : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat y))) :=
    arb_param_integral (hB := ⟨rfl⟩) (arb_locInt hσ w) (k := tsupport χ) χ.hasCompactSupport.isCompact
      (fun p x hx => by
        have : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [Ψ, this]) hΨ
  refine ⟨Metric.ball g₀ 1, fun p => ∫ y, Ψ p y • σ y w
      ∂((Formalism.REAL.muG ε).map (fun y : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat y)),
    Metric.isOpen_ball, Metric.mem_ball_self one_pos, key.contDiffOn, ?_⟩
  · intro g hg hgU
    obtain ⟨γ, rfl⟩ := arb_exists_umat (ε := ε) hgU
    beta_reduce
    rw [opConv_translate hσ w hα.continuous hαc γ, (Formalism.REAL.isClosedEmbeddingMatrix n ε).1.integral_map]
    congr 1
    funext y
    show α (Formalism.MainNotions.S.umat (γ⁻¹ * y)) • _ =
      ((χ (Formalism.MainNotions.S.umat y) : ℂ) * α (arbSharp ε (Formalism.MainNotions.S.umat γ) * Formalism.MainNotions.S.umat y)) • _
    have e1 : Formalism.MainNotions.S.umat (γ⁻¹ * y) = arbSharp ε (Formalism.MainNotions.S.umat γ) * Formalism.MainNotions.S.umat y := by
      show Formalism.MainNotions.S.umat γ⁻¹ * Formalism.MainNotions.S.umat y = _
      rw [arb_umat_inv]
    rw [e1]
    by_cases h0 : α (arbSharp ε (Formalism.MainNotions.S.umat γ) * Formalism.MainNotions.S.umat y) = 0
    · rw [h0]
      simp
    · have hy : Formalism.MainNotions.S.umat y ∈ K₀ := by
        refine ⟨(Formalism.MainNotions.S.umat γ, arbSharp ε (Formalism.MainNotions.S.umat γ) * Formalism.MainNotions.S.umat y),
          ⟨Metric.ball_subset_closedBall hg, subset_tsupport _ h0⟩, ?_⟩
        show Formalism.MainNotions.S.umat γ * (arbSharp ε (Formalism.MainNotions.S.umat γ) * Formalism.MainNotions.S.umat y) = Formalism.MainNotions.S.umat y
        rw [← Matrix.mul_assoc, ← arb_umat_inv]
        show Formalism.MainNotions.S.umat (γ * γ⁻¹) * Formalism.MainNotions.S.umat y = Formalism.MainNotions.S.umat y
        rw [mul_inv_cancel]
        exact Matrix.one_mul _
      have : χ (Formalism.MainNotions.S.umat y) = 1 := χ.one_of_mem_closedBall (hR hy)
      rw [this]
      simp
end ReciprocityTheory.ChartRestriction.DS
