-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.resolvent_weighted_lintegral_of_jointMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:30.319026+00:00
-- url     : https://prove2.me/submissions/6e279860-5fdc-4dc5-9fbb-138c396b0e27

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (U : Measure ℝ)
    (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hU : IsResolvent P X q U)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂U) = ∫⁻ t : ℝ≥0,
      ENNReal.ofReal (Real.exp (-q*(t : ℝ))) *
        (∫⁻ w, g (X t w) ∂P) ∂positiveTimeLebesgue := by
  let cal := positiveTimeLebesgue
  let k := fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  let law := cal.withDensity k
  let J := fun p : ℝ≥0 × Ω => X p.1 p.2
  have hk : Measurable k :=
    ((measurable_const.mul measurable_coe_nnreal_real).exp).ennreal_ofReal
  have hEq : U = (law.prod P).map J := by
    ext B hB
    rw [hU.2 B hB, Measure.map_apply hX hB, Measure.prod_apply (hX hB)]
    have hM := measurable_measure_prodMk_left (ν := P) (hX hB)
    exact (lintegral_withDensity_eq_lintegral_mul cal hk hM).symm
  have hJg : Measurable (fun p : ℝ≥0 × Ω => g (X p.1 p.2)) := hg.comp hX
  rw [hEq, lintegral_map hg hX, lintegral_prod _ hJg.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul cal hk
    (hJg.lintegral_prod_right' (ν := P))
