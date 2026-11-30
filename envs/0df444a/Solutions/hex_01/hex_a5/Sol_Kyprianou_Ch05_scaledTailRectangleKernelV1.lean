-- Prove2me | solution 1 for Kyprianou.Ch05.scaledTailRectangleKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:17:10.219441+00:00
-- url     : https://prove2.me/submissions/9213871c-c78c-440b-9430-59f6376beea5

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Scaled upper-tail rectangle kernel in pre-passage coordinates. -/
theorem solution (U Pi : Measure Real) (x a b c : Real)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hbc : b < c) (hc : c < 1) :
    jumpPotentialKernel U Pi x (Ioi (a*x)) (Ico (b*x) (c*x)) =
      ∫⁻ v in Ioc ((1-c)*x) ((1-b)*x), Pi (Ioi ((1+a)*x-v)) ∂U := by
  classical
  let V := Ioc ((1-c)*x) ((1-b)*x)
  have hV : V ⊆ Icc 0 x := by
    intro v hv
    exact ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hmem (v : Real) : x-v ∈ Ico (b*x) (c*x) ↔ v ∈ V := by
    change b*x ≤ x-v ∧ x-v < c*x ↔ (1-c)*x < v ∧ v ≤ (1-b)*x
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hinner (v : Real) :
      (∫⁻ z in Ioi (x-v),
        (if z-(x-v) ∈ Ioi (a*x) ∧ x-v ∈ Ico (b*x) (c*x)
          then (1 : ENNReal) else 0) ∂Pi) =
        V.indicator (fun v => Pi (Ioi ((1+a)*x-v))) v := by
    by_cases hv : v ∈ V
    · rw [indicator_of_mem hv]
      have he : (fun z : Real => if z-(x-v) ∈ Ioi (a*x) ∧
          x-v ∈ Ico (b*x) (c*x) then (1 : ENNReal) else 0) =
          (Ioi ((1+a)*x-v)).indicator (fun _ => (1 : ENNReal)) := by
        funext z
        have hz : z-(x-v) ∈ Ioi (a*x) ↔ z ∈ Ioi ((1+a)*x-v) := by
          change a*x < z-(x-v) ↔ (1+a)*x-v < z
          constructor <;> intro h <;> linarith
        simp [hz, (hmem v).mpr hv, Set.indicator]
      rw [he, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by nlinarith)),
        setLIntegral_one]
    · rw [indicator_of_notMem hv]
      have hn : x-v ∉ Ico (b*x) (c*x) := fun h => hv ((hmem v).mp h)
      simp [hn]
  unfold jumpPotentialKernel
  calc
    _ = ∫⁻ v in Icc 0 x, V.indicator (fun v => Pi (Ioi ((1+a)*x-v))) v ∂U := by
      apply lintegral_congr
      intro v
      rw [← hinner v]
      apply lintegral_congr
      intro z
      by_cases h : z-(x-v) ∈ Ioi (a*x) ∧ x-v ∈ Ico (b*x) (c*x)
      · simp only [if_pos h]
      · simp only [if_neg h]
    _ = _ := by
      rw [lintegral_indicator (show MeasurableSet V from measurableSet_Ioc),
        Measure.restrict_restrict_of_subset hV]
