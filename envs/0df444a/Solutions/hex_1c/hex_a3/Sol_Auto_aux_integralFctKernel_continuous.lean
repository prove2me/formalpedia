-- Prove2me | solution 1 for Auto.aux_integralFctKernel_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:55:56.685682+00:00
-- url     : https://prove2.me/submissions/d67c8ce6-47ef-481e-a1ed-d2212ebeef17

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ) :
    Continuous (fun u : EuclideanSpace ℝ (Fin 2) =>
      (integralFctKernel (fun x => psi x) u : ℂ)) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun u t =>
    aux_bf_realRescaled t (fun x => psi x) (u 0) *
      aux_bf_realRescaled t (fun x => psi x) (u 1) * t⁻¹
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F.uncurry
      (univ ×ˢ Ioi (0 : ℝ)) := by
    dsimp [F, aux_bf_realRescaled]
    have hne : ∀ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioi (0 : ℝ),
        p.2 ≠ 0 := by
      rintro ⟨u, t⟩ ⟨-, ht⟩
      exact ne_of_gt ht
    fun_prop
  have hcontR : Continuous (fun u : EuclideanSpace ℝ (Fin 2) =>
      ∫ t : ℝ in Icc (1 : ℝ) 2, F u t) :=
    (aux_contDiff_infty_setIntegral_Icc_of_contDiffOn F hF).continuous
  have heq : (fun u : EuclideanSpace ℝ (Fin 2) =>
      integralFctKernel (fun x => psi x) u) =
      fun u => ∫ t : ℝ in Icc (1 : ℝ) 2, F u t := by
    funext u
    rfl
  exact Complex.ofRealCLM.continuous.comp (by simpa [heq] using hcontR)
end Auto
