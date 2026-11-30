-- Prove2me | solution 1 for integrable_memLp_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:11.040996+00:00
-- url     : https://prove2.me/submissions/8524931e-e70b-4e88-8de7-096e50759281

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f : ℂ → ℂ} (hf : AEStronglyMeasurable f) {D : ℝ}
    (hD : ∀ ξ, ‖f ξ‖ ≤ D * (1 + ‖ξ‖) ^ (-3 : ℝ)) : Integrable f ∧ MemLp f 2 := by
  have hint : Integrable (fun ξ : ℂ => (1 + ‖ξ‖) ^ (-3 : ℝ)) :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  have hint6 : Integrable (fun ξ : ℂ => (1 + ‖ξ‖) ^ (-6 : ℝ)) :=
    integrable_one_add_norm (by rw [Complex.finrank_real_complex]; norm_num)
  refine ⟨Integrable.mono' (hint.const_mul D) hf (Eventually.of_forall hD), ?_⟩
  have hm : MemLp (fun ξ : ℂ => D * (1 + ‖ξ‖) ^ (-3 : ℝ)) 2 := by
    refine (memLp_two_iff_integrable_sq_norm (hint.const_mul D).aestronglyMeasurable).2 ?_
    refine (hint6.const_mul (D ^ 2)).congr (Eventually.of_forall fun ξ => ?_)
    have h0 : 0 < 1 + ‖ξ‖ := by positivity
    have e : ((1 + ‖ξ‖) ^ (-3 : ℝ)) ^ (2 : ℕ) = (1 + ‖ξ‖) ^ (-6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, e]
  refine hm.of_le hf (Eventually.of_forall fun ξ => (hD ξ).trans (le_abs_self _))
