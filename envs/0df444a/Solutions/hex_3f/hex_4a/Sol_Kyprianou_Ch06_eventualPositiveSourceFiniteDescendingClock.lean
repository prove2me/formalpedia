-- Prove2me | solution 1 for Kyprianou.Ch06.eventualPositiveSourceFiniteDescendingClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:55:57.999389+00:00
-- url     : https://prove2.me/submissions/1a5d3483-91bf-43bd-a185-5267da401942

import Theorems.hex_87.hex_c4.Thm_Kyprianou_Ch06_WorkerC_boundedContactsFiniteLifetime
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Eventual strict positivity of a real Levy source bounds its descending local time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (F : NNReal → MeasurableSpace Omega) (L : NNReal → Omega → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) L)
    (hPos : ∀ᵐ w ∂P, ∃ b : NNReal, ∀ t > b, 0 < X t w) :
    ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t : NNReal, L t w ≤ a := by
  let Y : NNReal → Omega → ℝ := fun t w => -X t w
  have hY := Bridges.negRealLevyProcessV2 P X hX
  have hc := Bridges.genericCadlag P Y hY.2.2.2.2
  filter_upwards [hPos,hL.2.2.2.1,hX.2.1,hc] with w hp hl hz hcad
  obtain ⟨b,hb⟩ := hp
  have hcon : MaximumContactTimes Y w ⊆ Iic b := by
    intro t ht
    by_contra! h
    have ht' : b < t := lt_of_not_ge h
    have hn : 0 ≤ runningMaximum Y t w := by
      have hd : BddAbove ((fun u => Y u w) '' Icc 0 t) := by
        simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => Y u w) hcad 1 t
      have h0 : Y 0 w = 0 := by simp [Y,hz]
      rw [runningMaximum,← h0]
      exact le_csSup hd ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    change Y t w = runningMaximum Y t w at ht
    rw [← ht] at hn
    dsimp [Y] at hn
    linarith [hb t ht']
  have hflat := (WorkerC.boundedContactsFiniteLifetime Y L w b hl.2.1 hl.2.2 hcon).1
  refine ⟨L b w,fun t => ?_⟩
  by_cases ht : t ≤ b
  · exact hl.2.1 ht
  · rw [hflat t (le_of_not_ge ht)]
