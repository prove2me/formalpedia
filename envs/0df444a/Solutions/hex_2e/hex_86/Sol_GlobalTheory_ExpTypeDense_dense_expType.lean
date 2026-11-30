-- Prove2me | solution 1 for GlobalTheory.ExpTypeDense.dense_expType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:21.637796+00:00
-- url     : https://prove2.me/submissions/d10a151b-8820-4060-a228-be8f6aa78526

import Mathlib
import Definitions.hex_11.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartz
import Theorems.hex_43.hex_81.Thm_GlobalTheory_ExpTypeDense_norm_iteratedFDeriv_fourier_le
import Theorems.hex_43.hex_8d.Thm_GlobalTheory_ExpTypeDense_norm_iteratedFDeriv_comp_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open scoped FourierTransform SchwartzMap
open MeasureTheory
open GlobalTheory GlobalTheory.ExpTypeDense
namespace GlobalTheory.ExpTypeDense
theorem _root_.solution :
    (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
      Dense {φ : SchwartzMap W ℂ | HasCompactSupport (⇑φ)}) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    Dense {ψ : SchwartzMap V ℂ | ∃ A ρ : ℝ, ∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j} := by
  intro hc V _ _ _
  let T : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  let C := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) T
  let Ci := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) T.symm
  let Fe := SchwartzMap.fourierTransformCLE ℂ (E := 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ℂ))
  let Φ : 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ℂ) →L[ℂ] 𝓢(V, ℂ) :=
    C.comp (Fe : 𝓢(EuclideanSpace ℝ (Fin (Module.finrank ℝ V)), ℂ) →L[ℂ] _)
  have hsurj : Function.Surjective Φ := by
    intro ψ
    refine ⟨Fe.symm (Ci ψ), ?_⟩
    ext y
    simp [Φ, C, Ci]
  refine (hsurj.denseRange.dense_image Φ.continuous (hc _)).mono ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨R, hR⟩ := hh.isCompact.isBounded.subset_closedBall 0
  refine ⟨∫ v, ‖h v‖, 4 * Real.pi * max R 1 * ‖(T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))‖,
    fun j y => ?_⟩
  have e : ⇑(Φ h) = (𝓕 (h : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → ℂ)) ∘
      (T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) := by
    funext y
    simp only [Φ, C, ContinuousLinearMap.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe]
    rfl
  have hsm : ContDiff ℝ j (𝓕 (h : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) → ℂ)) := (𝓕 h).smooth j
  have hI0 : 0 ≤ ∫ v, ‖h v‖ := integral_nonneg fun v => norm_nonneg _
  rw [e]
  refine (norm_iteratedFDeriv_comp_le _ hsm y).trans ?_
  rw [mul_pow, ← mul_assoc]
  gcongr
  exact norm_iteratedFDeriv_fourier_le h (le_max_right R 1)
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))) j _
end GlobalTheory.ExpTypeDense
