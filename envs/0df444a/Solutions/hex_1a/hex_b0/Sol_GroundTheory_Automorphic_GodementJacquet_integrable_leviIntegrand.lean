-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integrable_leviIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:00:10.762829+00:00
-- url     : https://prove2.me/submissions/6012d5f1-e6c7-4adb-a338-546e8a04c650

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta
import Theorems.hex_e0.hex_cc.Thm_GroundTheory_Automorphic_GodementJacquet_leviIntegrand_eq
import Theorems.hex_b7.hex_9c.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_of_le_indicator
import Theorems.hex_54.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_leviIntegrand
import Theorems.hex_ad.hex_f0.Thm_GroundTheory_Automorphic_GodementJacquet_mem_of_isLeviSchwartz
import Theorems.hex_73.hex_e9.Thm_GroundTheory_Automorphic_GodementJacquet_IsLeviSchwartz_exists_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (θ : levi F n β →* ℝ≥0) (hθ : Continuous θ)
    {μ : Measure (levi F n β)} {Ψ : Matrix (Fin n) (Fin n) F → ℂ} (hΨ : IsLeviSchwartz β Ψ)
    (w : W) (ℓ : Module.Dual ℂ W) (s : ℂ)
    (hconv : ∀ k : Set.range β → ℤ, ∫⁻ m, {m : levi F n β | ∀ b, k b ≤ blockOrd F b m}.indicator
      (fun m => ‖coeffIntegrand σ θ w ℓ s m‖ₑ) m ∂μ < ⊤) :
    Integrable (leviIntegrand σ θ Ψ w ℓ s) μ := by
  obtain ⟨C, hC⟩ := hΨ.exists_bound
  obtain ⟨r, A, hinv, hsupp⟩ := hΨ
  refine integrable_of_le_indicator (continuous_leviIntegrand hσ θ hθ ⟨r, A, hinv, hsupp⟩ w ℓ s)
    (le_max_right C 0) (hconv fun b => -((blockSize β b : ℤ) * A)) fun m => ?_
  rw [leviIntegrand_eq, norm_mul]
  by_cases h0 : Ψ ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = 0
  · rw [h0, norm_zero, zero_mul]
    exact mul_nonneg (le_max_right C 0) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · rw [Set.indicator_of_mem (mem_of_isLeviSchwartz hsupp h0)]
    exact mul_le_mul_of_nonneg_right ((hC _ (mem_levi.1 m.2)).trans (le_max_left _ _))
      (norm_nonneg _)
end GroundTheory.Automorphic.GodementJacquet
