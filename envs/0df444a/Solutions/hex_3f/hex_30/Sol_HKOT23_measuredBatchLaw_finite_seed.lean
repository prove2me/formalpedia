-- Prove2me | solution 1 for HKOT23.measuredBatchLaw_finite_seed
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T18:25:01.84319+00:00
-- url     : https://prove2.me/submissions/4a1b3209-9cb1-490c-a3f3-24964b03a142

import Mathlib
import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability

set_option autoImplicit false
open MeasureTheory HKOT23
open scoped ENNReal
theorem solution
    {d m : ℕ} {S : Type} [Fintype S]
    (V : S → Matrix.unitaryGroup (Fin d) ℂ) (c : ℝ≥0∞)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (hμ : μ = c • ∑ r : S, Measure.dirac (V r))
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (hborn : Measurable (fun z => ENNReal.ofReal (singleBornWeight u z))) :
    measuredBatchLaw m μ u =
      ∑ a : Fin m → S × Fin d,
        (∏ i : Fin m, c * ENNReal.ofReal (singleBornWeight u (V (a i).1, (a i).2))) •
          Measure.dirac (fun i : Fin m => (V (a i).1, (a i).2)) := by
  classical
  let U : Type := Matrix.unitaryGroup (Fin d) ℂ
  let record (a : S × Fin d) : U × Fin d := (V a.1, a.2)
  let weight (a : S × Fin d) : ℝ≥0∞ := c * ENNReal.ofReal (singleBornWeight u (record a))
  have hone (E : Set (U × Fin d)) (hE : MeasurableSet E) :
      measuredPairLaw μ u E = ∑ a : S × Fin d, if record a ∈ E then weight a else 0 := by
    let g : U × Fin d → ℝ≥0∞ := E.indicator (fun z => ENNReal.ofReal (singleBornWeight u z))
    have hg : Measurable g := hborn.indicator hE
    have hgSum : Measurable (fun v : U => ∑ j : Fin d, g (v,j)) := by
      exact Finset.measurable_sum _ fun j _ => hg.comp (measurable_id.prodMk measurable_const)
    rw [measuredPairLaw, withDensity_apply _ hE, ← lintegral_indicator hE]
    change (∫⁻ z, g z ∂μ.prod Measure.count) = _
    rw [lintegral_prod _ hg.aemeasurable]
    simp_rw [lintegral_count, tsum_fintype]
    rw [hμ, lintegral_smul_measure, lintegral_finsetSum_measure]
    simp_rw [lintegral_dirac' _ hgSum]
    rw [Fintype.sum_prod_type]
    simp only [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (V r,j) ∈ E <;> simp [g, record, weight, Set.indicator_apply, hj]
  letI : IsProbabilityMeasure (measuredPairLaw μ u) := measuredPairLaw_probability μ u hu
  unfold measuredBatchLaw
  refine Measure.pi_eq ?_
  intro E hE
  have hrect : MeasurableSet (Set.univ.pi E) := MeasurableSet.univ_pi hE
  have hmem (a : Fin m → S × Fin d) :
      (fun i => record (a i)) ∈ Set.univ.pi E ↔ ∀ i, record (a i) ∈ E i := by
    simp [Set.mem_pi]
  have hcoord (i : Fin m) := hone (E i) (hE i)
  simp_rw [hcoord]
  rw [Fintype.prod_sum]
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change ((∏ i, weight (a i)) • Measure.dirac (fun i => record (a i))) (Set.univ.pi E) = _
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hrect]
  by_cases ha : ∀ i, record (a i) ∈ E i
  · have hm := (hmem a).mpr ha
    rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
    exact Finset.prod_congr rfl fun i _ => (if_pos (ha i)).symm
  · have hm := mt (hmem a).mp ha
    rw [Set.indicator_of_notMem hm, mul_zero]
    obtain ⟨i, hi⟩ := not_forall.mp ha
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
