-- Prove2me | solution 1 for Mata2024.Bridges.rawHazardDiscountEvaluation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:46:56.311975+00:00
-- url     : https://prove2.me/submissions/523a9ee1-db49-4cb4-98b9-4e911c7eaef7

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {U : Type} [MeasurableSpace U] (k : ℝ≥0×U → ℝ) (hk : Measurable k) :
    Measurable (fun z : ℝ≥0×U =>
      Real.exp (-(∫ s in (0:ℝ)..(z.1:ℝ), k (s.toNNReal,z.2)))) := by
  let F (z : (ℝ≥0×U)×ℝ) :=
    if 0 < z.2 ∧ z.2 ≤ (z.1.1:ℝ) then k (z.2.toNNReal,z.1.2) else 0
  have hmF : Measurable F := Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((measurable_coe_nnreal_real.comp measurable_fst).comp measurable_fst)))
    (hk.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
    measurable_const
  have h (z : ℝ≥0×U) : (∫ s,F (z,s)) = ∫ s in (0:ℝ)..(z.1:ℝ),k (s.toNNReal,z.2) := by
    have H (s : ℝ) : F (z,s) = (Ioc (0:ℝ) (z.1:ℝ)).indicator (fun u => k (u.toNNReal,z.2)) s := by
      simp [F,indicator_apply,mem_Ioc]
    simp_rw [H]
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le z.1.coe_nonneg]
  have hm : Measurable (fun z : ℝ≥0×U => ∫ s,F (z,s)) := hmF.stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [← h]
  exact Real.continuous_exp.measurable.comp hm.neg
