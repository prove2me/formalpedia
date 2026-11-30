-- Prove2me | solution 1 for MeasureTheory.norm_rpow_condExp_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:05:03.956842+00:00
-- url     : https://prove2.me/submissions/ddbbedea-4e52-45c2-b6b1-23f2b78408da

import Theorems.hex_fb.hex_32.Thm_ENNReal_div_le_one_of_le
import Theorems.hex_a6.hex_aa.Thm_ENNReal_div_pow
import Theorems.hex_3a.hex_70.Thm_ENNReal_le_one_div_iff
import Theorems.hex_8c.hex_cb.Thm_ENNReal_ofReal_one_div
import Theorems.hex_bc.hex_35.Thm_ENNReal_one_le_toReal
import Theorems.hex_6e.hex_37.Thm_ENNReal_rpow_iSup
import Theorems.hex_c2.hex_bb.Thm_ENNReal_sum_geometric_two_le
import Theorems.hex_a1.hex_9f.Thm_ENNReal_toReal_pos_of_one_le
import Theorems.hex_52.hex_fc.Thm_MeasureTheory_enorm_condExp_le
import Theorems.hex_5f.hex_da.Thm_convexOn_rpow_norm
import Theorems.hex_ea.hex_b2.Thm_convexOn_subsingleton
import Theorems.hex_e3.hex_d1.Thm_lpNorm_congr
import Theorems.hex_99.hex_5d.Thm_lpNorm_rpow_nnreal_eq_integral
import Definitions.hex_20.hex_9c.Def_BrownianMotion_Auxiliary_ENNReal_F000_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Jensen's inequality for conditional expectations
-/


open MeasureTheory Filter ENNReal
open scoped NNReal

open MeasureTheory

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {s : Set E} {f : Ω → E} {φ : E → ℝ}

variable [IsFiniteMeasure μ]

theorem solution {p : ℝ≥0∞} (one_le_p : 1 ≤ p) (p_ne_top : p ≠ ∞) (hf : MemLp f p μ) :
    ∀ᵐ ω ∂μ, ‖μ[f|m] ω‖ ^ p.toReal ≤ μ[fun ω ↦ ‖f ω‖ ^ p.toReal|m] ω := by
  by_cases hm : m ≤ mΩ
  swap; · simp [condExp_of_not_le, hm, (toReal_pos_of_one_le one_le_p p_ne_top).ne']
  have hf' : Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ := by
    rwa [integrable_norm_rpow_iff hf.aestronglyMeasurable (by positivity) p_ne_top]
  have hc : Continuous (fun x : E ↦ ‖x‖ ^ p.toReal) := by fun_prop (disch := positivity)
  filter_upwards [ConvexOn.map_condExp_le_univ hm
    (convexOn_rpow_norm (one_le_toReal one_le_p p_ne_top))
    hc.lowerSemicontinuous (hf.integrable one_le_p) hf'] with _ h using h
