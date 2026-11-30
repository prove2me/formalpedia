-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PackEmb.logcurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:04:18.30689+00:00
-- url     : https://prove2.me/submissions/a89d127e-b617-4429-a037-0d7465fd9331

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Definitions.hex_1c.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ToL2CongrOnUnitaryBis
import Theorems.hex_71.hex_3b.Thm_GlobalTheory_CompanionTheory_PackEmb_exp_flip
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_33.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_S7_Jm_mul_self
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PackEmb
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.RightRule
variable {n : ℕ} {ε : Fin n → Bool}
open Filter Topology
open scoped Matrix.Norms.Operator
namespace GlobalTheory.CompanionTheory.PackEmb
theorem _root_.solution (n : ℕ) (ε : Fin n → Bool) (m : ℝ → Matrix (Fin n) (Fin n) ℂ) (Y₀ : Matrix (Fin n) (Fin n) ℂ) (s₀ : ℝ)
    (hm : ∀ i j, HasDerivAt (fun s => m s i j) (Y₀ i j) s₀) (h1 : m s₀ = 1)
    (hU : ∀ᶠ s in nhds s₀, Formalism.REAL.inUJ ε (m s)) :
    ∃ Y : ℝ → Matrix (Fin n) (Fin n) ℂ, (∀ i j, HasDerivAt (fun s => Y s i j) (Y₀ i j) s₀) ∧ Y s₀ = 0 ∧
      ∀ᶠ s in nhds s₀, Formalism.REAL.inG ε (Y s) ∧ NormedSpace.exp (Y s) = m s := by
  have hS : HasStrictFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) 0 :=
    hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℂ)
  have hLd := hS.to_localInverse
  have hLl := hS.eventually_left_inverse
  have hLr := hS.eventually_right_inverse
  set L := hS.localInverse _ _ _ with hL
  rw [NormedSpace.exp_zero] at hLd hLr
  have hmd : HasDerivAt m Y₀ s₀ := by
    have e : m = fun s => ∑ i, ∑ j, m s i j • Matrix.single i j (1 : ℂ) := by
      funext s
      conv_lhs => rw [Matrix.matrix_eq_sum_single (m s)]
      simp [Matrix.smul_single]
    have e2 : Y₀ = ∑ i, ∑ j, Y₀ i j • Matrix.single i j (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y₀]
      simp [Matrix.smul_single]
    rw [e, e2]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hm i j).smul_const _
  have hYd : HasDerivAt (fun s => L (m s)) Y₀ s₀ := by
    exact hLd.hasFDerivAt.comp_hasDerivAt_of_eq s₀ hmd h1.symm
  have hY0 : L (m s₀) = 0 := by
    have h := hLl.self_of_nhds
    rw [NormedSpace.exp_zero] at h
    rw [h1]
    exact h
  have hYt : Tendsto (fun s => L (m s)) (𝓝 s₀) (𝓝 0) := by
    have h := hYd.continuousAt.tendsto
    rwa [hY0] at h
  have hmt : Tendsto m (𝓝 s₀) (𝓝 1) := by
    have h := hmd.continuousAt.tendsto
    rwa [h1] at h
  have hflip : Continuous (fun Z : Matrix (Fin n) (Fin n) ℂ => -(Formalism.REAL.Jm ε * Zᴴ * Formalism.REAL.Jm ε)) :=
    ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const).neg
  have hYt' : Tendsto (fun s => -(Formalism.REAL.Jm ε * (L (m s))ᴴ * Formalism.REAL.Jm ε)) (𝓝 s₀) (𝓝 0) := by
    have h : Tendsto (fun s => -(Formalism.REAL.Jm ε * (L (m s))ᴴ * Formalism.REAL.Jm ε)) (𝓝 s₀)
        (𝓝 (-(Formalism.REAL.Jm ε * (0 : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε))) := (hflip.tendsto 0).comp hYt
    simpa using h
  refine ⟨fun s => L (m s), fun i j => ?_, hY0, ?_⟩
  · exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt.comp_hasDerivAt s₀ hYd
  · filter_upwards [hYt'.eventually hLl, hmt.eventually hLr, hU] with s h2 hr hu
    refine ⟨?_, hr⟩
    have hEq : -(Formalism.REAL.Jm ε * (L (m s))ᴴ * Formalism.REAL.Jm ε) = L (m s) := by
      have h3 := exp_flip hr hu
      rw [h3] at h2
      exact h2.symm
    show (L (m s))ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * L (m s) = 0
    have h4 : Formalism.REAL.Jm ε * L (m s) = -((L (m s))ᴴ * Formalism.REAL.Jm ε) := by
      calc Formalism.REAL.Jm ε * L (m s) = Formalism.REAL.Jm ε * -(Formalism.REAL.Jm ε * (L (m s))ᴴ * Formalism.REAL.Jm ε) := by rw [hEq]
        _ = -((L (m s))ᴴ * Formalism.REAL.Jm ε) := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Formalism.REAL.Jm_mul_self, Matrix.one_mul]
    rw [h4, add_neg_cancel]
end GlobalTheory.CompanionTheory.PackEmb
