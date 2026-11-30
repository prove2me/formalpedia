-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.memSobolev_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:24:49.389217+00:00
-- url     : https://prove2.me/submissions/6edbcece-186c-4e81-ab0c-a3b66e1c92a7

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_c4.hex_cd.Thm_GroundTheory_Automorphic_Sobolev_memSobolev_iff_fourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (x₀ : E) {t : ℝ} (ht : t < -(Module.finrank ℝ E : ℝ) / 2) :
    MemSobolev t 2 (TemperedDistribution.delta x₀ : 𝓢'(E, ℂ)) := by
  rw [memSobolev_iff_fourier]
  refine ⟨fun ξ ↦ ((𝐞 (-inner ℝ ξ x₀) : Circle) : ℂ), ?_, fun φ ↦ ?_⟩
  · have hint := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := (volume : Measure E))
      (r := -2 * t) (by linarith)
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ weight t ξ • ((𝐞 (-inner ℝ ξ x₀) : Circle) : ℂ))
        volume :=
      ((weight_hasTemperateGrowth (E := E) t).1.continuous.smul (by fun_prop)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hint.congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [smul_eq_mul, norm_mul, Circle.norm_coe, mul_one, norm_weight]
    rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  · rw [TemperedDistribution.fourier_apply, TemperedDistribution.delta_apply,
      SchwartzMap.fourier_coe, Real.fourier_eq]
    congr 1; ext v
    rw [Circle.smul_def, smul_eq_mul, smul_eq_mul, mul_comm]
end GroundTheory.Automorphic.Sobolev
