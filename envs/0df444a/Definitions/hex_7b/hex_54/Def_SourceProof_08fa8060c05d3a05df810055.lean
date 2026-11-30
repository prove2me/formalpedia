-- Prove2me | Definitions.hex_7b.hex_54.Def_SourceProof_08fa8060c05d3a05df810055
-- name    : SourceProof_08fa8060c05d3a05df810055
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:35:38.525687+00:00
-- url     : https://prove2.me/theorems/7b546fd1-fe94-46d3-a8ab-d1280f64ce15
-- title:
--   Source proof: e Lp Norm indicator tail eq set Integral of nonneg
-- statement:
--   This module preserves the source proof of e Lp Norm indicator tail eq set Integral of nonneg in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L106-L121

import Definitions.hex_20.hex_35.Def_SourceProof_f7cb8ea8e3c12c1477aab9f8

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


theorem _root_.Prove2MeSourceProof.h_08fa8060c05d3a05df810055 {f : Ω → ℝ}
    (hf : Integrable f μ) (hnonneg : 0 ≤ᵐ[μ] f) (c : ℝ≥0) :
    eLpNorm ({ω | c < ‖f ω‖₊}.indicator f) 1 μ =
      ENNReal.ofReal (∫ ω in {ω | c < f ω}, f ω ∂μ) := by
  rw [_root_.Prove2MeSourceProof.h_f7cb8ea8e3c12c1477aab9f8 hf]
  apply congrArg
  calc
  _ = ∫ (ω : Ω) in {ω | c < f ω}, ‖f ω‖ ∂μ := by
    apply setIntegral_congr_set
    filter_upwards [hnonneg] with ω hω
    apply propext
    change ((c : ℝ) < ‖f ω‖) ↔ (c : ℝ) < f ω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f ω from hω)]
  _ = _ := by
    refine setIntegral_congr_fun₀
      (aestronglyMeasurable_const.nullMeasurableSet_lt hf.aestronglyMeasurable) fun ω hω => ?_
    exact Real.norm_of_nonneg (c.2.trans hω.le)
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


