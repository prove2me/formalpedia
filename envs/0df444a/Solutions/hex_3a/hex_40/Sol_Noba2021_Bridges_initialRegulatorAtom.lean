-- Prove2me | solution 1 for Noba2021.Bridges.initialRegulatorAtom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:45:59.480958+00:00
-- url     : https://prove2.me/submissions/196baf42-1c6e-4b45-bf05-db79d8b83950

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    pathMeasure A {0} = ENNReal.ofReal (A 0) := by
  obtain ⟨B,hB0,hB,hBm⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hA hA0 hAr
  have hh : Tendsto B (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hB0 s hs).symm
  have hleft := tendsto_nhds_unique (B.mono.tendsto_leftLim (0 : ℝ)) hh
  have hB' : B 0 = A 0 := by simpa using hB 0
  rw [← hBm,B.measure_singleton,hleft,sub_zero,hB']
