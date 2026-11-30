-- Prove2me | Definitions.hex_52.hex_2c.Def_SourceProof_650b7098f620aa4310e44016
-- name    : SourceProof_650b7098f620aa4310e44016
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-19T15:13:50.065538+00:00
-- url     : https://prove2.me/theorems/522c10e7-85ac-4539-83b4-37374a629fa2
-- title:
--   LevyStochCalc source module: SourceProof_650b7098f620aa4310e44016
-- statement:
--   The original source theorem `LevyStochCalc.Brownian.Martingale.brownianMotion_memLp_2` comes from the `LevyStochCalc.Brownian.Martingale` module. The staged Lean declaration includes its source proof and dependency references.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_d2.hex_80.Def_LevyStochCalc_Brownian_Continuity_F000
import Definitions.hex_2e.hex_7c.Def_LevyStochCalc_Brownian_Continuity_F001
import Definitions.hex_01.hex_b6.Def_LevyStochCalc_Brownian_Continuity_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Natural filtration, martingale property, quadratic variation

Brownian motion `W` generates the *natural filtration*

  `ℱ_t := σ(W_s : s ≤ t)`,

w.r.t. which `W` is a martingale, and has *quadratic variation*

  `⟨W⟩_t = t`.

The quadratic-variation identity `(dW)² = dt` is the cornerstone of the Itô
formula; without it the second-order Taylor term in the diffusion case would
not produce the `½ σ² f''` correction.

## References

* Karatzas–Shreve, *Brownian Motion and Stochastic Calculus*, 1991, §1.5 + §3.1.

## Proof structure

1. Construct `naturalFiltration W` via `MeasureTheory.Filtration.natural`.
2. Adaptedness is automatic via `MeasureTheory.Filtration.stronglyAdapted_natural`.
3. Conditional-expectation identity: `𝔼[W_t | ℱ_s] = W_s` reduces to
   `𝔼[W_t − W_s | ℱ_s] = 0`. This requires:
   * **σ-algebra independence**: `σ(W_t − W_s) ⊥⊥ ℱ_s` under `P`. This is the
     structure field `BrownianMotion.joint_increment_independent`, read through
     the description of `naturalFiltration W` at `s` as `⨆ j ∈ Set.Iic s, σ(W_j)`;
     it is stronger than the derived pairwise statement
     `BrownianMotion.increment_independent`.
   * **Mean zero of increment**: `𝔼[W_t − W_s] = ∫ x, x ∂(gaussianReal 0 ⟨t-s⟩) = 0`
     by `ProbabilityTheory.integral_id_gaussianReal`.
   * **`condExp_indep_eq`**: independence + measurability ⇒ `𝔼[X | ℱ] = 𝔼[X]` a.s.

## Downstream modules

The conditional-expectation identities for Brownian increments live in
`LevyStochCalc.Brownian.MartingaleCondExp`, the martingale property and the quadratic variation
`⟨W⟩_t = t` in `LevyStochCalc.Brownian.MartingaleQuadVar`, and their counterparts for the
right-continuation of the natural filtration in `LevyStochCalc.Brownian.MartingaleRightCont`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Martingale

universe u

section Moments
variable {Ω : Type u} [MeasurableSpace Ω]


theorem _root_.Prove2MeSourceProof.h_650b7098f620aa4310e44016
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P)
    (s : ℝ) :
    MeasureTheory.MemLp (W.W s) 2 P := by
  by_cases hs_neg : s < 0
  · -- s < 0: W_s = 0 a.s.
    refine ⟨(W.measurable_eval s).aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    have h_zero : ∀ᵐ ω ∂P, ‖W.W s ω‖ₑ ^ ((2 : ℝ≥0∞).toReal) = 0 := by
      filter_upwards [W.negative_zero s hs_neg] with ω hω
      rw [hω]; simp
    rw [MeasureTheory.lintegral_congr_ae h_zero]
    simp
  push Not at hs_neg
  have hs := hs_neg
  by_cases hs_zero : s = 0
  · subst hs_zero
    refine ⟨(W.measurable_eval 0).aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    have h_zero : ∀ᵐ ω ∂P, ‖W.W 0 ω‖ₑ ^ ((2 : ℝ≥0∞).toReal) = 0 := by
      filter_upwards [W.initial_zero] with ω hω
      rw [hω]; simp
    rw [MeasureTheory.lintegral_congr_ae h_zero]
    simp
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs_zero)
    have h_eq : (fun ω => W.W s ω) =ᵐ[P] fun ω => W.W s ω - W.W 0 ω := by
      filter_upwards [W.initial_zero] with ω hω
      rw [hω]; ring
    have h_map : P.map (fun ω => W.W s ω)
        = ProbabilityTheory.gaussianReal 0 ⟨s, hs⟩ := by
      rw [MeasureTheory.Measure.map_congr h_eq]
      have := W.increment_gaussian (le_refl 0) hs_pos
      simpa using this
    have h_memLp_id : MeasureTheory.MemLp (id : ℝ → ℝ) 2
        (ProbabilityTheory.gaussianReal 0 ⟨s, hs⟩) :=
      ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := ⟨s, hs⟩) 2
    rw [show (W.W s : Ω → ℝ) = id ∘ W.W s from rfl]
    rw [← h_map] at h_memLp_id
    exact (MeasureTheory.memLp_map_measure_iff (by fun_prop)
      (W.measurable_eval s).aemeasurable).mp h_memLp_id
end Moments

end LevyStochCalc.Brownian.Martingale


