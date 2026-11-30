-- Prove2me | Definitions.hex_7a.hex_5f.Def_SourceProof_8168e32d87d839df946d7cb4
-- name    : SourceProof_8168e32d87d839df946d7cb4
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-21T13:00:27.51082+00:00
-- url     : https://prove2.me/theorems/7a5fc459-04f8-45b7-b225-ee14e6e4c783
-- title:
--   LevyStochCalc source module: SourceProof_8168e32d87d839df946d7cb4
-- statement:
--   The original source theorem `LevyStochCalc.Ito.JumpFormula.ae_lintegral_compensatorDriftIntegrand_lt_top_c12` comes from the `LevyStochCalc.Ito.ItoLevyBoundedDerivsSolutionIntegrandsC12` module. The staged Lean declaration includes its source proof and dependency references.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_cd.hex_1d.Def_LevyStochCalc_Ito_ItoLevyBoundedDerivsSolutionIntegrands_F000
import Definitions.hex_31.hex_56.Def_LevyStochCalc_Ito_JumpFormulaContinuityC12_F000
import Definitions.hex_cc.hex_4d.Def_SourceProof_9c3d4cc8c9faeace6fe19b19

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Admissibility of the derived integrands of a `C^{1,2}` state function along a path

The two stochastic integrals of the Itô–Lévy formula carry the integrands `(∇u)ᵀσ` and
`u(x + γ) − u(x)` evaluated along a path. For a state function of class `C^{1,2}` with bounded
gradient and jointly measurable coefficients, each of these is jointly measurable, progressively
measurable in the sense its integral asks for, and of finite energy on every window on which the
coefficient along the path has; the compensator-drift integrand is jointly measurable and, for a
bounded Hessian, has finite mark energy on a window, almost surely.

## Main statements

* `LevyStochCalc.Ito.JumpFormula.measurable_diffusionIntegrand_path_c12`,
  `LevyStochCalc.Ito.JumpFormula.progressivelyMeasurable_diffusionIntegrand_path_c12` — the
  admissibility of `(∇u)ᵀσ` along the path.
* `LevyStochCalc.Ito.JumpFormula.measurable_jumpIncrement_path_c12`,
  `LevyStochCalc.Ito.JumpFormula.markedProgressivelyMeasurable_jumpIncrement_path_c12`,
  `LevyStochCalc.Ito.JumpFormula.lintegral_sq_jumpIncrement_path_lt_top_c12` — the admissibility
  of `u(x + γ) − u(x)` along the path.
* `LevyStochCalc.Ito.JumpFormula.measurable_compensatorDriftIntegrand_path_c12`,
  `LevyStochCalc.Ito.JumpFormula.ae_lintegral_compensatorDriftIntegrand_lt_top_c12` — the
  measurability and the mark integrability of the compensator-drift integrand along the path.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace LevyStochCalc.Ito.JumpFormula

open LevyStochCalc.Ito.Setting LevyStochCalc.Ito.Picard LevyStochCalc.Ito.BigJump
  LevyStochCalc.Probability

universe u v

section DerivedIntegrands

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
  {coeffs : JumpDiffusionCoeffs n d E} {u : ℝ → (Fin n → ℝ) → ℝ}
  {X : ℝ → Ω → Fin n → ℝ}

omit [IsProbabilityMeasure P] in

theorem _root_.Prove2MeSourceProof.h_8168e32d87d839df946d7cb4 (hu : IsC12 u)
    {K₂ : ℝ} (hK₂ : ∀ s x i j, |hessian u s x i j| ≤ K₂)
    (hγ : Measurable fun q : ℝ × (Fin n → ℝ) × E => coeffs.γ q.1 q.2.1 q.2.2)
    (hXm : Measurable (Function.uncurry X))
    (hγm : ∀ i : Fin n, Measurable fun p : Ω × ℝ × E => coeffs.γ p.2.1 (X p.2.1 p.1) p.2.2 i)
    (hγq : ∀ i : Fin n, ∀ T' : ℝ, 0 < T' →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T', ∫⁻ e,
        (‖coeffs.γ s (X s ω) e i‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖compensatorDriftIntegrand u coeffs.γ s (X s ω) e‖₊ : ℝ≥0∞) ∂ν ∂volume < ⊤ := by
  have hK₂' : ∀ s x i j, |LevyStochCalc.Ito.JumpFormula.hessian u s x i j| ≤ max K₂ 0 :=
    fun s x i j => (hK₂ s x i j).trans (le_max_left _ _)
  set C : ℝ := (n : ℝ) ^ 2 * max K₂ 0 * n with hC
  have hC0 : 0 ≤ C := by positivity
  -- the pointwise bound, in extended form
  have hpt : ∀ ω s e, (‖LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e‖₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal C * ∑ i, (‖coeffs.γ s (X s ω) e i‖₊ : ℝ≥0∞) ^ 2 := by
    intro ω s e
    have hreal : |LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e|
        ≤ C * ∑ i, coeffs.γ s (X s ω) e i ^ 2 := by
      have h := LevyStochCalc.Ito.JumpFormula.abs_mixedCompensatorDriftIntegrand_le_c12 hu (γ := coeffs.γ) hK₂'
        (le_max_right _ _) s (X s ω) (X s ω) e
      rw [hC]
      calc |LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e|
          ≤ (n : ℝ) ^ 2 * max K₂ 0 * ((n : ℝ) * ∑ i, coeffs.γ s (X s ω) e i ^ 2) := h
        _ = (n : ℝ) ^ 2 * max K₂ 0 * n * ∑ i, coeffs.γ s (X s ω) e i ^ 2 := by ring
    rw [show ((‖LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e‖₊ : ℝ≥0∞))
        = ‖LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e‖ₑ from rfl,
      Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e|
        ≤ ENNReal.ofReal (C * ∑ i, coeffs.γ s (X s ω) e i ^ 2) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal C * ∑ i, (‖coeffs.γ s (X s ω) e i‖₊ : ℝ≥0∞) ^ 2 := by
        rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => (LevyStochCalc.Ito.Picard.sq_coe_nnnorm_real _).symm)
  have hm : ∀ i, Measurable fun p : Ω × ℝ × E =>
      (‖coeffs.γ p.2.1 (X p.2.1 p.1) p.2.2 i‖₊ : ℝ≥0∞) ^ 2 :=
    fun i => (((hγm i).nnnorm).coe_nnreal_ennreal).pow_const 2
  -- the energy of the integrand is finite
  have houter : ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e‖₊ : ℝ≥0∞) ∂ν ∂volume ∂P < ⊤ := by
    refine lt_of_le_of_lt
      (lintegral_mono fun ω => lintegral_mono fun s => lintegral_mono fun e => hpt ω s e) ?_
    have hC' : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    simp_rw [lintegral_const_mul' _ _ hC']
    rw [LevyStochCalc.Ito.JumpFormula.lintegral_window_mark_sum
      (f := fun i ω s e => (‖coeffs.γ s (X s ω) e i‖₊ : ℝ≥0∞) ^ 2) hm T]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.mpr fun i _ => hγq i T hT)
  have hfm : Measurable fun p : Ω × ℝ × E =>
      (‖LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ p.2.1 (X p.2.1 p.1) p.2.2‖₊ : ℝ≥0∞) :=
    (_root_.Prove2MeSourceProof.h_9c3d4cc8c9faeace6fe19b19 hu hγ hXm).nnnorm.coe_nnreal_ennreal
  exact ae_lt_top (LevyStochCalc.Poisson.Compensated.measurable_markEnergy
    (f := fun ω s e => (‖LevyStochCalc.Ito.JumpFormula.compensatorDriftIntegrand u coeffs.γ s (X s ω) e‖₊ : ℝ≥0∞)) hfm T)
    houter.ne
end DerivedIntegrands

end LevyStochCalc.Ito.JumpFormula


