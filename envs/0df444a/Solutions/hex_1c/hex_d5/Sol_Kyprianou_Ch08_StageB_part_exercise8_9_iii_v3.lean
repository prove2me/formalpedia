-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_9_iii_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:01:44.162662+00:00
-- url     : https://prove2.me/submissions/1a40bcf8-4bca-4206-96bc-44d55f6f0371

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch08_StageB_componentFiniteMeanJumpLossV1
import Theorems.hex_41.hex_05.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_ii_v3
import Theorems.hex_02.hex_73.Thm_Kyprianou_Ch08_StageB_componentNormalizedJumpLossV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution : exercise8_9_iii_v3 := by
  intro Ω mΩ P hP D n C triples hC hBV hDrift
  obtain ⟨hd,hR⟩ := part_exercise8_9_ii_v3 Ω P D n C triples hC (fun i => (hBV i).1) hDrift
  refine ⟨hd,?_⟩
  intro i
  have hE : {w | RuinedByComponent n C i 0 w} =
      {w | ComponentClaimPrePost n C i 0 univ w} := by
    ext w
    simp [ComponentClaimPrePost]
  rw [hE, hR i univ MeasurableSet.univ]
  simp only [mem_univ, true_and]
  let _ : SigmaFinite (triples i).levyMeasure := (triples i).levyMeasure_isLevyMeasure.sigmaFinite
  rw [componentNormalizedJumpLossV1 _ _ hd, componentFiniteMeanJumpLossV1 P D n C triples i hC
    (hBV i).1 (hBV i).2]
