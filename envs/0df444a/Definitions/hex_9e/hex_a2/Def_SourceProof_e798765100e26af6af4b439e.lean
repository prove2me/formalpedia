-- Prove2me | Definitions.hex_9e.hex_a2.Def_SourceProof_e798765100e26af6af4b439e
-- name    : SourceProof_e798765100e26af6af4b439e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:44:28.031092+00:00
-- url     : https://prove2.me/theorems/9ea269c3-6ca5-40aa-b38f-4b17d6872d20
-- title:
--   Source proof: uniform Integrable of e Lp Norm le
-- statement:
--   This module preserves the source proof of uniform Integrable of e Lp Norm le in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L283-L341

import Definitions.hex_4a.hex_84.Def_SourceProof_7b053825c4e3e5e1e4b4d5b2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Uniform integrability

-/

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

section UniformIntegrable

variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}


theorem _root_.Prove2MeSourceProof.h_e798765100e26af6af4b439e {X : ι → Ω → E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [IsFiniteMeasure μ] (p q : ℝ≥0∞) (hp : q < p) (hq : 1 ≤ q) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hX2_source : ∀ i, Convexity.sourceELpNorm (X i) p μ ≤ C) :
    UniformIntegrable X q μ := by
  have hX1 (i : ι) : AEStronglyMeasurable (X i) μ := by
    classical
    by_contra hn
    have h := hX2_source i
    simp [Convexity.sourceELpNorm, hn, hC] at h
  have hX2 (i : ι) : eLpNorm (X i) p μ ≤ C := by
    simpa only [_root_.Prove2MeSourceProof.h_7b053825c4e3e5e1e4b4d5b2 (hX1 i)] using hX2_source i
  lift C to ℝ≥0 using hC
  have hq' : q ≠ ∞ := by
    contrapose hp
    simp [hp]
  have hpq_top : q⁻¹ - p⁻¹ ≠ ∞ :=
    ENNReal.sub_ne_top (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hq).ne')
  have hr : 0 < (q⁻¹ - p⁻¹).toReal :=
    ENNReal.toReal_pos (tsub_pos_of_lt (ENNReal.inv_lt_inv.2 hp)).ne' hpq_top
  refine ⟨hX1, fun ε hε ↦ ?_, ?_⟩
  · have {s : Set Ω} (hs : MeasurableSet s) (t : ι) :
        eLpNorm (s.indicator (X t)) q μ ≤
          (eLpNorm (X t) p μ) * (μ s) ^ (q⁻¹ - p⁻¹).toReal := calc
      eLpNorm (s.indicator (X t)) q μ
        = eLpNorm ((s.indicator (fun _ ↦ 1 : Ω → ℝ)) • (X t)) q μ := by
        congr with ω
        simp [Set.indicator]
      _ ≤ eLpNorm (s.indicator (fun _ ↦ 1 : Ω → ℝ)) (q⁻¹ - p⁻¹)⁻¹ μ *
          eLpNorm (X t) p μ := by
        haveI : (q⁻¹ - p⁻¹)⁻¹.HolderTriple p q := ⟨by
          rw [inv_inv, tsub_add_cancel_of_le (by simp [hp.le])]⟩
        exact eLpNorm_smul_le_mul_eLpNorm (hX1 t) (aestronglyMeasurable_const.indicator hs)
      _ = (eLpNorm (X t) p μ) * (μ s) ^ (q⁻¹ - p⁻¹).toReal := by
        rw [eLpNorm_indicator_const hs, mul_comm]
        · simp
        · exact ENNReal.inv_ne_zero.2 hpq_top
        · simpa [tsub_eq_zero_iff_le]
    let δ : ℝ≥0∞ := (ENNReal.ofReal ε / (C + 1)) ^ (q⁻¹ - p⁻¹).toReal⁻¹
    have hδ : 0 < δ := ENNReal.rpow_pos_of_nonneg
      (ENNReal.div_pos (ENNReal.ofReal_pos.mpr hε).ne' (by simp)) (by positivity)
    have hδtop : δ ≠ ∞ := by
      dsimp [δ]
      apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simp)
    refine ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hδtop, fun t s hs hμs ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hδtop] at hμs
    calc eLpNorm (s.indicator (X t)) q μ
      _ ≤ eLpNorm (X t) p μ * μ s ^ (q⁻¹ - p⁻¹).toReal := this hs t
      _ ≤ (C + 1) * ((ENNReal.ofReal ε / (C + 1)) ^ (q⁻¹ - p⁻¹).toReal⁻¹) ^ (q⁻¹ - p⁻¹).toReal := by
        gcongr
        exact (hX2 t).trans le_self_add
      _ = (C + 1) * (ENNReal.ofReal ε / (C + 1)) := by rw [ENNReal.rpow_inv_rpow hr.ne']
      _ ≤ ENNReal.ofReal ε := ENNReal.mul_div_le
  · let (eq := D_def) D : ℝ≥0∞ := μ Set.univ ^ (1 / q.toReal - 1 / p.toReal)
    have hD : D ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ (by simp)
      by_cases hp' : p = ∞
      · simp [hp']
      simp only [one_div, sub_nonneg]
      rw [inv_le_inv₀, ENNReal.toReal_le_toReal hq' hp']
      · exact hp.le
      · exact ENNReal.toReal_pos (zero_le.trans_lt hp |>.ne') hp'
      · exact ENNReal.toReal_pos (zero_lt_one.trans_le hq |>.ne') hq'
    lift D to ℝ≥0 using hD with E
    refine ⟨E * C, fun t ↦ ?_⟩
    grw [eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le (hX1 t), hX2]
    simp [D_def, mul_comm]
variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [Countable ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration μ 𝓕]

omit [Countable ι]

variable [FirstCountableTopology ι]

end UniformIntegrable

section Martingale

/-! ### Uniformly integrable martingales -/

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E} {τ : Ω → WithTop ι} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace ι]

end Martingale

end MeasureTheory


