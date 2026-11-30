-- Prove2me | solution 1 for GlobalTheory.Bergman.finite_and_finrank_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:43:10.720801+00:00
-- url     : https://prove2.me/submissions/ba29c476-d674-4a24-b615-23875e7e4848

import Mathlib
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FiniteAndFinrankLeOfPointwise
import Theorems.hex_25.hex_e3.Thm_P2M_GlobalTheory_Bergman_finite_and_finrank_le__87fdc9f85408

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.Bergman
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.Bergman
theorem _root_.solution [IsFiniteMeasure μ]
    [∀ x, FiniteDimensional ℂ (E x)] {r : ℕ} (hr : ∀ x, finrank ℂ (E x) ≤ r)
    (l : ∀ x, V →ₗ[ℂ] E x) (hmeas : ∀ f, AEStronglyMeasurable (fun x => ‖l x f‖) μ)
    (hsep : ∀ f, (∀ x, l x f = 0) → f = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f x, ‖l x f‖ ^ 2 ≤ C * ∫ y, ‖l y f‖ ^ 2 ∂μ) :
    FiniteDimensional ℂ V ∧ (finrank ℂ V : ℝ) ≤ r * C * μ.real Set.univ := by
  have hint : ∀ f, Integrable (fun x => ‖l x f‖ ^ 2) μ := fun f =>
    Integrable.of_bound ((hmeas f).pow 2) (C * ∫ y, ‖l y f‖ ^ 2 ∂μ)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]; exact h f x)
  have hpos : ∀ f, ∫ x, ‖l x f‖ ^ 2 ∂μ = 0 → f = 0 := fun f hf => hsep f fun x => by
    have := h f x
    rw [hf, mul_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (by positivity)))
  letI := (l2InnerCore μ l hint hpos).toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore (l2InnerCore μ l hint hpos).toCore
  exact finite_and_finrank_le' hr l hint (l2_inner_product_norm_sq_eq_integral l hint hpos) hC
    fun f x => by rw [l2_inner_product_norm_sq_eq_integral l hint hpos f]; exact h f x
end GlobalTheory.Bergman
