-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.compactifiedLaplaceTailLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:38:50.61695+00:00
-- url     : https://prove2.me/submissions/d35ead30-8d39-41cf-92a9-8ccdff4ae2b2

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_a4.hex_da.Thm_AvramDividend_Classical_avram_p2_m_uniqueness_unit_moments_imply_weak_convergence
import Theorems.hex_1d.hex_53.Thm_Kyprianou_Ch05_finiteMeasureContinuitySet
import Theorems.hex_5c.hex_e1.Thm_Kyprianou_Ch05_WorkerF_compactificationSupport
import Mathlib.MeasureTheory.Measure.FiniteMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Exponentially compactify the finite measures, obtain weak convergence from unit-interval moments, then apply the continuity-set theorem to the image of the strict tail. -/
theorem solution
    (N : ℝ → FiniteMeasure ℝ) (R : FiniteMeasure ℝ) (C : ℝ≥0)
    (hmass : ∀ᶠ x in atTop, (N x).mass ≤ C)
    (hs : ∀ᶠ x in atTop, (N x : Measure ℝ) (Iio 0) = 0)
    (hR : (R : Measure ℝ) (Iio 0) = 0)
    (hL : ∀ n : ℕ, Tendsto
      (fun x => ∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(R : Measure ℝ))))
    (u : ℝ) (hu : (R : Measure ℝ) {u} = 0) :
    Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal) atTop
      (nhds (((R : Measure ℝ) (Ioi u)).toReal)) := by
  let g : ℝ → ℝ := fun z => Real.exp (-z)
  have hg : Measurable g := by fun_prop
  let M : ℝ → FiniteMeasure ℝ := fun x => (N x).map g
  let Q : FiniteMeasure ℝ := R.map g
  have hm : ∀ᶠ x in atTop, (M x).mass ≤ C :=
    hmass.mono fun x hx => (FiniteMeasure.mass_map_le g (N x)).trans hx
  have hunit : ∀ᶠ x in atTop, (M x : Measure ℝ) (Icc 0 1)ᶜ = 0 :=
    hs.mono fun x hx => Kyprianou.Ch05.WorkerF.compactificationSupport (N x) hx
  have hQ : (Q : Measure ℝ) (Icc 0 1)ᶜ = 0 :=
    Kyprianou.Ch05.WorkerF.compactificationSupport R hR
  have hmom (ν : FiniteMeasure ℝ) (n : ℕ) :
      (∫⁻ y, (ENNReal.ofReal y)^n ∂(ν.map g : Measure ℝ)) =
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(ν : Measure ℝ) := by
    rw [FiniteMeasure.toMeasure_map, lintegral_map (by fun_prop) hg]
    apply lintegral_congr
    intro z
    rw [← ENNReal.ofReal_pow (Real.exp_pos (-z)).le, ← Real.exp_nat_mul]
    congr 2
    ring
  have hM : Tendsto M atTop (nhds Q) := by
    apply AvramDividend.Classical.avram_p2_m_uniqueness_unit_moments_imply_weak_convergence
      atTop C M Q hm
    · filter_upwards [hunit] with x hx
      change ((M x : Measure ℝ) (Icc 0 1)ᶜ).toNNReal = 0
      rw [hx, ENNReal.toNNReal_zero]
    · change ((Q : Measure ℝ) (Icc 0 1)ᶜ).toNNReal = 0
      rw [hQ, ENNReal.toNNReal_zero]
    · intro n
      simpa only [M, Q, hmom] using hL n
  have hpre : g ⁻¹' Iio (g u) = Ioi u := by
    ext z
    change Real.exp (-z) < Real.exp (-u) ↔ u < z
    rw [Real.exp_lt_exp]
    exact neg_lt_neg_iff
  have hsingle : g ⁻¹' {g u} = {u} := by
    ext z
    change Real.exp (-z) = Real.exp (-u) ↔ z = u
    constructor
    · intro h
      exact neg_injective (Real.exp_injective h)
    · rintro rfl
      rfl
  have hnull : (Q : Measure ℝ) (frontier (Iio (g u))) = 0 := by
    rw [frontier_Iio, show (Q : Measure ℝ) = Measure.map g (R : Measure ℝ) from rfl,
      Measure.map_apply hg (measurableSet_singleton _), hsingle, hu]
  have h := Kyprianou.Ch05.finiteMeasureContinuitySet atTop M Q hM
    (Iio (g u)) hnull
  simpa only [M, Q, FiniteMeasure.toMeasure_map, Measure.map_apply hg measurableSet_Iio,
    hpre] using h
