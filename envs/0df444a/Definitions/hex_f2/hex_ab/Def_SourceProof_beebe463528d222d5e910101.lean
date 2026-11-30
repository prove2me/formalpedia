-- Prove2me | Definitions.hex_f2.hex_ab.Def_SourceProof_beebe463528d222d5e910101
-- name    : SourceProof_beebe463528d222d5e910101
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-20T22:52:18.149362+00:00
-- url     : https://prove2.me/theorems/f2ab97c6-13cf-4e75-b4be-f6f153091459
-- title:
--   LevyStochCalc source module: SourceProof_beebe463528d222d5e910101
-- statement:
--   The original source theorem `LevyStochCalc.Brownian.Ito.ae_tendsto_quadVar_clamp` comes from the `LevyStochCalc.Ito.ItoFormulaUnboundedIntegrands` module. The staged Lean declaration includes its source proof and dependency references.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_df.hex_59.Def_LevyStochCalc_Ito_ItoFormulaUnboundedIntegrands_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Integrands of the clamped approximation of a vector Itô process

For a function whose first and second derivatives are bounded, the drift integrals, the quadratic
variation terms and the diffusion integrands built from the coefficients clamped at a level growing
to infinity converge to the ones built from the original coefficients: the drift and quadratic
variation terms pathwise, the diffusion integrands in energy on a bounded window.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory LevyStochCalc.Brownian.Multidim
open scoped NNReal ENNReal Topology

universe u

section Clamped

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n d : ℕ} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Limits

variable (W : Multidim.MultidimBrownianMotion P d)
  (ℱ' : Filtration ℝ ‹MeasurableSpace Ω›)

omit [IsProbabilityMeasure P] in

theorem _root_.Prove2MeSourceProof.h_beebe463528d222d5e910101
    {f'' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} (hf''c : Continuous f'')
    {K₂ : ℝ} (hK₂0 : 0 ≤ K₂) (hf''bd : ∀ z, ‖f'' z‖ ≤ K₂)
    {H : Fin n → Fin d → Ω → ℝ → ℝ} (hm : ∀ p k, Measurable (Function.uncurry (H p k)))
    {T : ℝ}
    (hq : ∀ (p : Fin n) (k : Fin d), ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖H p k ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {X : ℝ → Ω → Fin n → ℝ} {Y : ℕ → ℝ → Ω → Fin n → ℝ}
    (hYm : ∀ i, Measurable (Function.uncurry fun ω s => Y i s ω))
    {ns : ℕ → ℕ} (hge : ∀ i, i ≤ ns i)
    (hae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Filter.Tendsto (fun i => Y i s ω) Filter.atTop (𝓝 (X s ω))) :
    ∀ᵐ ω ∂P, ∀ p q : Fin n, Filter.Tendsto (fun i => ∫ s in Set.Ioc (0 : ℝ) T,
        coordDeriv₂ f'' p q (Y i s ω)
          * ∑ k : Fin d, clampCoeff H (ns i) p k ω s * clampCoeff H (ns i) q k ω s ∂volume)
      Filter.atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ) T,
        coordDeriv₂ f'' p q (X s ω) * ∑ k : Fin d, H p k ω s * H q k ω s ∂volume)) := by
  have hmemall : ∀ᵐ ω ∂P, ∀ (p : Fin n) (k : Fin d),
      MeasureTheory.MemLp (H p k ω) 2 (volume.restrict (Set.Icc (0 : ℝ) T)) := by
    rw [MeasureTheory.ae_all_iff]
    intro p
    rw [MeasureTheory.ae_all_iff]
    intro k
    exact LevyStochCalc.Brownian.Ito.ae_memLp_two_window (hm p k) (hq p k)
  filter_upwards [hae, hmemall] with ω hω hmem
  intro p q
  have haeIoc : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      Filter.Tendsto (fun i => Y i s ω) Filter.atTop (𝓝 (X s ω)) :=
    MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hω
  have hprodint : ∀ k : Fin d,
      IntegrableOn (fun s => |H p k ω s * H q k ω s|) (Set.Ioc (0 : ℝ) T) volume := by
    intro k
    have h0 : IntegrableOn (fun s => |H p k ω s * H q k ω s|) (Set.Icc (0 : ℝ) T) volume :=
      (MeasureTheory.MemLp.integrable_mul (p := 2) (q := 2) (hmem p k) (hmem q k)).abs
    exact h0.mono_set Set.Ioc_subset_Icc_self
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun s => K₂ * ∑ k : Fin d, |H p k ω s * H q k ω s|) (fun i => ?_) ?_ (fun i => ?_) ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    refine ((LevyStochCalc.continuous_coordDeriv₂ hf''c p q).measurable.comp
      (Measurable.of_uncurry_left (hYm i))).mul ?_
    refine Finset.measurable_sum _ fun k _ => ?_
    exact ((LevyStochCalc.continuous_clampAt (((ns i : ℕ) : ℝ))).measurable.comp
      (Measurable.of_uncurry_left (hm p k))).mul
      ((LevyStochCalc.continuous_clampAt (((ns i : ℕ) : ℝ))).measurable.comp
        (Measurable.of_uncurry_left (hm q k)))
  · exact (MeasureTheory.integrable_finsetSum _ fun k _ => hprodint k).const_mul K₂
  · refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (LevyStochCalc.abs_coordDeriv₂_le hf''bd p q _) ?_ (abs_nonneg _) hK₂0
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (LevyStochCalc.abs_clampAt_le_abs (Nat.cast_nonneg _) _)
      (LevyStochCalc.abs_clampAt_le_abs (Nat.cast_nonneg _) _) (abs_nonneg _) (abs_nonneg _)
  · filter_upwards [haeIoc] with s hs
    refine ((LevyStochCalc.continuous_coordDeriv₂ hf''c p q).continuousAt.tendsto.comp hs).mul ?_
    exact tendsto_finsetSum _ fun k _ =>
      (LevyStochCalc.Brownian.Ito.tendsto_clampAt_comp hge (H p k ω s)).mul (LevyStochCalc.Brownian.Ito.tendsto_clampAt_comp hge (H q k ω s))
end Limits

end Clamped

end LevyStochCalc.Brownian.Ito


