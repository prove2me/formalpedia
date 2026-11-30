-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.lintegral_lt_top_of_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:52:12.510131+00:00
-- url     : https://prove2.me/submissions/2d8ccbab-892e-4d92-8b6d-b83672e50973

import Mathlib
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
import Definitions.hex_e1.hex_6e.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedLevi
import Theorems.hex_28.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    {S : Finset ι} {g : ι → X → ℂ} {a : ι → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hg : ∀ p ∈ S, Integrable (g p) μ) (hle : ∀ x, ‖f x‖ ≤ ∑ p ∈ S, a p * ‖g p x‖) :
    ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤ := by
  calc ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ∫⁻ x, ∑ p ∈ S, ENNReal.ofReal (a p) * ‖g p x‖ₑ ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ofReal_norm]
        calc ENNReal.ofReal ‖f x‖ ≤ ENNReal.ofReal (∑ p ∈ S, a p * ‖g p x‖) :=
              ENNReal.ofReal_le_ofReal (hle x)
          _ = ∑ p ∈ S, ENNReal.ofReal (a p) * ‖g p x‖ₑ := by
              rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (ha p) (norm_nonneg _)]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [ENNReal.ofReal_mul (ha p), ofReal_norm]
    _ = ∑ p ∈ S, ENNReal.ofReal (a p) * ∫⁻ x, ‖g p x‖ₑ ∂μ := by
        rw [lintegral_finsetSum' _ fun p hp =>
          ((hg p hp).aestronglyMeasurable.enorm).const_mul _]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.sum_lt_top.2 fun p hp =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg p hp).2
end GroundTheory.Automorphic.GodementJacquet
