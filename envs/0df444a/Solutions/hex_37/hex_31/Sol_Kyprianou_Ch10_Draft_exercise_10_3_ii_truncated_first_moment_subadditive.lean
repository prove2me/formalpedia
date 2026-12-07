-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_ii_truncated_first_moment_subadditive
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:41:19.05083+00:00
-- url     : https://prove2.me/submissions/63be450f-1d83-4030-845d-b281e2ffa94c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- O1a: branching subadditivity of the truncated first moment.

With `F t y = ∫⁻ m in Iic b, ofReal m.toReal ∂ transition Y t y`, the
branching law says the mass from `x + y` is distributed as the sum of two
independent copies from `x` and `y`. Pointwise,
`(u + v) * 1{u + v ≤ b} ≤ u * 1{u ≤ b} + v * 1{v ≤ b}` (if `u + v ≤ b`
then `u, v ≤ b` and the truncated values add; otherwise the left side is
`0`), and integrating that pointwise bound over the product law gives the
inequality. The pairwise form is what the O2 assembly iterates
(`n = ⌊y⌋₊` times); it also gives the `1 + z` form at `x = 1`. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (b : Mass) (x y : Time)
    (hB : HasBranching Y) :
    (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t (x + y))
      ≤ (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t x)
        + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t y) := by
  classical
  haveI : IsProbabilityMeasure (Y.law x) := Y.probability x
  haveI : IsProbabilityMeasure (Y.law y) := Y.probability y
  have hf : Measurable (fun m : Mass => ENNReal.ofReal m.toReal) :=
    ENNReal.measurable_ofReal.comp ENNReal.measurable_toReal
  have hg : Measurable ((Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)) :=
    hf.indicator measurableSet_Iic
  have hφ : Measurable (fun z : Ω × Ω => Y.process t z.1 + Y.process t z.2) :=
    ((Y.measurable_coordinate t).comp measurable_fst).add
      ((Y.measurable_coordinate t).comp measurable_snd)
  -- Pointwise mechanism: truncated sum is bounded by the sum of truncations.
  have hpoint : ∀ a c : Ω,
      (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
          (Y.process t a + Y.process t c)
        ≤ (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
            (Y.process t a)
          + (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
              (Y.process t c) := by
    intro a c
    by_cases hsum : Y.process t a + Y.process t c ≤ b
    · have hu_le : Y.process t a ≤ b :=
        le_trans (le_add_of_nonneg_right zero_le) hsum
      have hv_le : Y.process t c ≤ b :=
        le_trans (le_add_of_nonneg_left zero_le) hsum
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hsum),
        Set.indicator_of_mem (Set.mem_Iic.mpr hu_le),
        Set.indicator_of_mem (Set.mem_Iic.mpr hv_le)]
      by_cases hu0 : Y.process t a = ⊤
      · simp [hu0]
      · by_cases hv0 : Y.process t c = ⊤
        · simp [hv0]
        · rw [ENNReal.toReal_add hu0 hv0,
            ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    · rw [Set.indicator_of_notMem (fun h => hsum (Set.mem_Iic.mp h))]
      exact zero_le
  -- The truncated moment from one initial mass, as an integral over its law.
  have hF : ∀ z : Time,
      (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t z)
        = ∫⁻ ω, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
            (Y.process t ω) ∂ Y.law z := by
    intro z
    rw [← MeasureTheory.lintegral_indicator measurableSet_Iic]
    exact MeasureTheory.lintegral_map hg (Y.measurable_coordinate t)
  calc (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t (x + y))
      = ∫⁻ z, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
          (Y.process t z.1 + Y.process t z.2)
          ∂ (Y.law x).prod (Y.law y) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Iic, hB]
        exact MeasureTheory.lintegral_map hg hφ
    _ = ∫⁻ a, ∫⁻ c, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
          (Y.process t a + Y.process t c) ∂ Y.law y ∂ Y.law x :=
        MeasureTheory.lintegral_prod _ (hg.comp hφ).aemeasurable
    _ ≤ ∫⁻ a, ∫⁻ c, ((Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
            (Y.process t a)
          + (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
              (Y.process t c)) ∂ Y.law y ∂ Y.law x :=
        MeasureTheory.lintegral_mono fun a =>
          MeasureTheory.lintegral_mono fun c => hpoint a c
    _ = (∫⁻ a, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
            (Y.process t a) ∂ Y.law x)
          + (∫⁻ c, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
              (Y.process t c) ∂ Y.law y) := by
        have hinner : ∀ a : Ω,
            (∫⁻ c, ((Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                  (Y.process t a)
                + (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                    (Y.process t c)) ∂ Y.law y)
              = (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                    (Y.process t a)
                  + ∫⁻ c, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                      (Y.process t c) ∂ Y.law y := by
          intro a
          rw [MeasureTheory.lintegral_add_left measurable_const _,
            MeasureTheory.lintegral_const, measure_univ, mul_one]
        rw [show (∫⁻ a, ∫⁻ c, ((Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                (Y.process t a)
              + (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                  (Y.process t c)) ∂ Y.law y ∂ Y.law x)
            = ∫⁻ a, ((Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                (Y.process t a)
              + ∫⁻ c, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                  (Y.process t c) ∂ Y.law y) ∂ Y.law x from
            MeasureTheory.lintegral_congr fun a => hinner a]
        rw [MeasureTheory.lintegral_add_left (f := fun a => (Set.Iic b).indicator
                (fun m : Mass => ENNReal.ofReal m.toReal) (Y.process t a))
              (hg.comp (Y.measurable_coordinate t))
              (fun _ => ∫⁻ c, (Set.Iic b).indicator (fun m : Mass => ENNReal.ofReal m.toReal)
                  (Y.process t c) ∂ Y.law y),
          MeasureTheory.lintegral_const, measure_univ, mul_one]
    _ = (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t x)
          + (∫⁻ m in Set.Iic b, ENNReal.ofReal m.toReal ∂ transition Y t y) := by
        rw [hF x, hF y]
