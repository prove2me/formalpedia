-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_9_ii_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:00:15.656964+00:00
-- url     : https://prove2.me/submissions/d44cbc56-d131-41c1-af24-ab78b3906636

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_cf.hex_05.Thm_Kyprianou_Ch08_StageB_competingComponentsTotalBoundedVariationV1
import Theorems.hex_5d.hex_4d.Thm_Kyprianou_Ch08_StageB_positiveDriftZeroPhiFromUpperPassageV1
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_61.hex_d7.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_i_v2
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

theorem solution : exercise8_9_ii_v3 := by
  intro Ω mΩ P hP D n C T hC hBV hD
  obtain ⟨ψ,W,hψ,hW,_⟩ := source_result8_1_v2 Ω P D
  have hT := competingComponentsTotalBoundedVariationV1 P D n C T hC hBV
  obtain ⟨hd,h0⟩ := (source_result8_6_v3 Ω P D ψ W hψ hW 0 le_rfl).2 hT
  have hφ := positiveDriftZeroPhiFromUpperPassageV1 P D ψ hψ hD
  refine ⟨hd,?_⟩
  intro i A hA
  rw [part_exercise8_9_i_v2 Ω P D n C T ψ W hC hD hψ hW i 0 le_rfl A hA]
  rw [← restrict_Ioi_eq_restrict_Ici]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 < y := hy
  have hz := (hW 0 le_rfl).2.1 (-y) (neg_neg_of_pos hy')
  simp only [killedHalflineDensity,hφ,neg_zero,zero_mul,Real.exp_zero,one_mul,zero_sub,hz,sub_zero,h0]
