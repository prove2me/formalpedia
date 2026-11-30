-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_schwartz_frozenOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:15:59.222881+00:00
-- url     : https://prove2.me/submissions/4c1ee03b-b398-4adb-81eb-26bdb75aa499

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Theorems.hex_c3.hex_0c.Thm_GroundTheory_Automorphic_Sobolev_fourier_mdir_apply
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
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
open MeasureTheory SchwartzMap LineDeriv FourierTransform Real
open scoped ContDiff
noncomputable section
variable {n : ℕ}
variable {m : ℕ} {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {v : EuclideanSpace ℝ (Fin n) → ℂ} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), (∀ x, ψ x = frozenOp A a m x₀ v x) ∧
      ∀ ξ, ‖(𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2 =
        (2 * π) ^ (2 * m) * ‖prinSymbol A a m x₀ ξ‖ ^ 2 * ‖𝓕 v ξ‖ ^ 2 := by
  set φ := hvc.toSchwartzMap hv
  refine ⟨∑ α ∈ A with mabs α = m, a α x₀ • ∂^{mdir α} φ, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · simp only [frozenOp, sum_apply, smul_apply, smul_eq_mul, iteratedLineDerivOp_eq_iteratedFDeriv]
    rfl
  · have hFψ : (𝓕 (∑ α ∈ A with mabs α = m, a α x₀ • ∂^{mdir α} φ) :
        𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ =
        (2 * π * Complex.I) ^ m * prinSymbol A a m x₀ ξ * 𝓕 v ξ := by
      simp only [FourierTransform.fourier_sum, FourierTransform.fourier_smul, sum_apply,
        smul_apply, smul_eq_mul, fourier_mdir_apply, prinSymbol, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.mem_filter] at hα
      rw [hα.2, show (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = 𝓕 v ξ from
        congrFun (fourier_coe φ) ξ]
      ring
    rw [hFψ, norm_mul, norm_mul, norm_pow]
    have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [h1]
    ring
end GroundTheory.Automorphic.Sobolev
