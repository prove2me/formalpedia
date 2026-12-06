-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.exponentialResidualMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:31:51.062683+00:00
-- url     : https://prove2.me/submissions/c8b9d411-dcc9-4f66-80ec-ac41e526528a

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The finite-time shifted survival law of a possibly infinite independent
exponential clock. The same equality covers the discount-zero clock. -/
theorem solution (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M] (q : ℝ)
    (hM : ∀ s : ℝ≥0, M (Set.Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ)))) (t : ℝ≥0) :
    Measure.map (fun u : WithTop ℝ≥0 => u - (t : WithTop ℝ≥0))
      (M.restrict (Set.Ioi (t : WithTop ℝ≥0))) =
    ENNReal.ofReal (Real.exp (-q * (t : ℝ))) • M := by
  let U := WithTop ℝ≥0
  let R := fun u : U => u - (t : U)
  have hR : Measurable R := by
    apply WithTop.measurable_of_measurable_comp_coe
    change Measurable (fun u : ℝ≥0 => (u : WithTop ℝ≥0) - (t : WithTop ℝ≥0))
    simpa only [id_eq, WithTop.coe_sub] using
      (measurable_id.sub_const t).withTop_coe
  have htail (s : ℝ≥0) : R ⁻¹' Set.Ioi (s : U) = Set.Ioi ((s + t : ℝ≥0) : U) := by
    ext u
    change (s : U) < R u ↔ ((s + t : ℝ≥0) : U) < u
    induction u using WithTop.recTopCoe with
    | top =>
      change (s : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0) - (t : WithTop ℝ≥0) ↔
        ((s + t : ℝ≥0) : WithTop ℝ≥0) < ⊤
      rw [WithTop.top_sub_coe]
      exact iff_of_true (WithTop.coe_lt_top s) (WithTop.coe_lt_top (s+t))
    | coe u =>
      change (s : WithTop ℝ≥0) < (u : WithTop ℝ≥0) - (t : WithTop ℝ≥0) ↔
        ((s + t : ℝ≥0) : WithTop ℝ≥0) < (u : WithTop ℝ≥0)
      rw [← WithTop.coe_sub, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
      exact lt_tsub_iff_right
  apply ext_of_generate_finite (Set.range (Set.Ioi : U → Set U))
    (borel_eq_generateFrom_Ioi U) isPiSystem_Ioi
  · rintro _ ⟨s, rfl⟩
    induction s using WithTop.recTopCoe with
    | top => simp
    | coe s =>
      have ht₀ : t ≤ s + t := by
        simpa only [zero_add] using add_le_add_left (show (0 : ℝ≥0) ≤ s from zero_le) t
      have hSubset : Set.Ioi (((s + t : ℝ≥0)) : U) ⊆ Set.Ioi (t : U) := by
        intro u hu
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht₀) hu
      rw [Measure.map_apply hR measurableSet_Ioi, htail,
        Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr hSubset,
        Measure.smul_apply, smul_eq_mul, hM, hM, NNReal.coe_add]
      rw [show -q * ((s : ℝ) + (t : ℝ)) = -q * (t : ℝ) + -q * (s : ℝ) by ring,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [Measure.map_apply hR MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one, hM]
