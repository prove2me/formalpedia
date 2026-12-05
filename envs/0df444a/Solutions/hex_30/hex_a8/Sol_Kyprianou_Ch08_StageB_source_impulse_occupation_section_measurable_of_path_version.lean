-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_impulse_occupation_section_measurable_of_path_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:00:10.983063+00:00
-- url     : https://prove2.me/submissions/e814e437-1b0e-44a4-96c8-08ee5637b19d

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_a1.hex_9e.Thm_Kyprianou_Ch08_StageB_killed_occupation_section_mass_measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X X' : ℝ≥0 → Ω → ℝ) (x a d y : ℝ)
    (hPath : ∀ᵐ w ∂P, ∀ t : ℝ≥0, X t w = X' t w)
    (hV : Measurable (Function.uncurry (Kyprianou.Ch08.StageB.supImpulseReserve X' x a d)))
    (hτ : Measurable (Kyprianou.Ch08.StageB.supImpulseRuin X' x a d)) :
    Measurable (fun t : ℝ≥0 => P {w | (t:WithTop ℝ≥0) <
      Kyprianou.Ch08.StageB.supImpulseRuin X x a d w ∧
      a-y ≤ Kyprianou.Ch08.StageB.supImpulseReserve X x a d t w}) := by
  let V := Kyprianou.Ch08.StageB.supImpulseReserve X x a d
  let V' := Kyprianou.Ch08.StageB.supImpulseReserve X' x a d
  let τ := Kyprianou.Ch08.StageB.supImpulseRuin X x a d
  let τ' := Kyprianou.Ch08.StageB.supImpulseRuin X' x a d
  have hG := Kyprianou.Ch08.StageB.killed_occupation_section_mass_measurable P V' τ' (a-y) hV hτ
  have hEq (t : ℝ≥0) :
      P {w | (t:WithTop ℝ≥0) < τ w ∧ a-y ≤ V t w} =
        P {w | (t:WithTop ℝ≥0) < τ' w ∧ a-y ≤ V' t w} := by
    apply measure_congr
    filter_upwards [hPath] with w hw
    have hPlus (b : ℝ) : tauPlus X b w = tauPlus X' b w := by
      simp only [tauPlus,hw]
    have hReserve (s : ℝ≥0) : V s w = V' s w := by
      simp only [V,V',Kyprianou.Ch08.StageB.supImpulseReserve,
        Kyprianou.Ch08.StageB.supImpulsePayments, hPlus, hw]
    have hRuin : τ w = τ' w := by
      change tauMinus V 0 w = tauMinus V' 0 w
      simp only [tauMinus,hReserve]
    change ((t:WithTop ℝ≥0) < τ w ∧ a-y ≤ V t w) =
      ((t:WithTop ℝ≥0) < τ' w ∧ a-y ≤ V' t w)
    rw [hReserve,hRuin]
  change Measurable (fun t : ℝ≥0 => P {w | (t:WithTop ℝ≥0) < τ w ∧ a-y ≤ V t w})
  simp_rw [hEq]
  exact hG
