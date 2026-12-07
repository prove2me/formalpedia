-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reflectedDriverLaplaceExponent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T08:58:32.107346+00:00
-- url     : https://prove2.me/submissions/16a4b183-c88f-493b-b3e9-eafcfd7efb96

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For a non-killed original driver under its own initial-state measure,
the reflected zero-origin coordinate has precisely the Chapter 8 exponent. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hT : Kyprianou.Ch10.HasKilledLaplaceExponent X (fun _ => (⊤ : ℝ≥0∞)) T)
    (x : ℝ) (D : Kyprianou.Ch08.ProcessData Ω)
    (hP : D.law = X.law x) (hX : D.X = fun t w => x - X.path t w) :
    Kyprianou.Ch08.IsLaplaceExponent D
      (fun β => Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal β)) := by
  intro β t hβ ht
  let f : Ω → ℝ := fun w => Real.exp (β * D.X t w)
  have hm : Measurable f := by
    rw [show f = fun w => Real.exp (β * (x - X.path t w)) by simp [f, hX]]
    exact (measurable_const.mul (measurable_const.sub (X.coordinate_measurable t))).exp
  have hnonneg : ∀ᵐ w ∂D.law, 0 ≤ f w :=
    Eventually.of_forall fun w => Real.exp_nonneg _
  have hL :
      (∫⁻ w, ENNReal.ofReal (f w) ∂D.law) =
        ENNReal.ofReal (Real.exp ((t : ℝ) *
          Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal β))) := by
    have H := hT x t (Real.toNNReal β)
    simp only [ENNReal.coe_lt_top, if_true, Real.coe_toNNReal β hβ] at H
    rw [hP, ← H]
    apply lintegral_congr
    intro w
    have he : β * (x - X.path t w) = -(β * (X.path t w - x)) := by ring
    simp only [f, hX, he]
  have hfinite : HasFiniteIntegral f D.law := by
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hL]
    exact ENNReal.ofReal_lt_top
  have hi : Integrable f D.law := ⟨hm.aestronglyMeasurable, hfinite⟩
  have hI : (∫ w, f w ∂D.law) =
      Real.exp ((t : ℝ) * Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal β)) := by
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hm.aestronglyMeasurable, hL,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  refine ⟨hi, ?_⟩
  change _ = Real.log (∫ w, f w ∂D.law) / (t : ℝ)
  rw [hI, Real.log_exp]
  exact (eq_div_iff (ne_of_gt (show 0 < (t : ℝ) from ht))).2 (mul_comm _ _)
