-- Prove2me | solution 1 for Mata2024.Bridges.boundedStoppedPathIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:36:52.877145+00:00
-- url     : https://prove2.me/submissions/20ded9c0-93dd-49a7-bc36-1e48f30086c3

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (F : ℝ≥0→ℝ) (hF : Measurable F) (hB : ∀ y, ‖F y‖ ≤ C) (T : ℝ≥0∞) :
    IntegrableOn (fun t : ℝ => if (t.toNNReal:ℝ≥0∞)<T
        then Real.exp (-α*t)*F t.toNNReal else 0) (Ici (0:ℝ)) ∧
    ‖∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T
        then Real.exp (-α*t)*F t.toNNReal else 0‖ ≤ C/α := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let K (t : ℝ) := if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-α*t)*F t.toNNReal else 0
  have hm : Measurable K := Measurable.ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const)
    ((Real.continuous_exp.measurable.comp (measurable_id.const_mul (-α))).mul
      (hF.comp measurable_real_toNNReal)) measurable_const
  have hE : Integrable (fun t : ℝ => Real.exp (-α*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)
  have hIC := hE.mul_const C
  have hbd (t : ℝ) : ‖K t‖ ≤ Real.exp (-α*t)*C := by
    unfold K
    split_ifs
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) hC
  refine ⟨hIC.mono' hm.aestronglyMeasurable (ae_of_all _ hbd),?_⟩
  have hI : (∫ t in Ici (0:ℝ),Real.exp (-α*t)) = 1/α := by
    rw [← restrict_Ioi_eq_restrict_Ici,integral_exp_mul_Ioi (neg_neg_of_pos hα)]
    simp
  have HH := norm_integral_le_of_norm_le hIC (ae_of_all _ hbd)
  have K' : (∫ t,Real.exp (-α*t)*C ∂μ) = C/α := by
    rw [integral_mul_const]
    change (∫ t in Ici (0:ℝ),Real.exp (-α*t))*C = _
    rw [hI]
    ring
  exact HH.trans_eq K'
