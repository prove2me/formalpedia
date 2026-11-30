-- Prove2me | solution 1 for Kyprianou.Ch05.measurableUniversalMonotoneLeftEvaluationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:36:47.982234+00:00
-- url     : https://prove2.me/submissions/41e82550-70d9-4d35-bd28-0af764f3ab5c

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem solution
    : ∃ L : (NNReal → ℝ) × NNReal → ℝ, Measurable L ∧
      ∀ (f : NNReal → ℝ), Monotone f →
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t : NNReal, 0 < t → L (f,t) = Function.leftLim f t := by
  obtain ⟨R,hRm,hR⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let eps : ℕ → NNReal := fun n => (1/2 : NNReal)^n
  have hp (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  have he : Tendsto eps atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let L : (NNReal → ℝ) × NNReal → ℝ :=
    fun p => limUnder atTop (fun n : ℕ => R (p.1,p.2-eps n))
  have hL (n : ℕ) : Measurable (fun p : (NNReal → ℝ) × NNReal => R (p.1,p.2-eps n)) :=
    hRm.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))
  refine ⟨L,(StronglyMeasurable.limUnder (fun n => (hL n).stronglyMeasurable)).measurable,?_⟩
  intro f hm hr t ht
  have hlow : Tendsto (fun n : ℕ => t-eps n) atTop (nhds t) := by
    simpa only [tsub_zero] using tendsto_const_nhds.sub he
  have hlim : Tendsto (fun n : ℕ => t-eps n) atTop (nhdsWithin t (Iio t)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlow,Eventually.of_forall fun n => tsub_lt_self ht (hp n)⟩
  change limUnder atTop (fun n : ℕ => R (f,t-eps n)) = _
  simp_rw [hR f hr]
  exact ((hm.tendsto_leftLim t).comp hlim).limUnder_eq
