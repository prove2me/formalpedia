-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_sum_smul
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T13:17:39.02249+00:00
-- url     : https://prove2.me/submissions/497a8553-61fc-485a-934f-95d43899d0d8

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem disk_riemannHilbert_sum_smul_aux (A : ℂ → ℂ →L[ℝ] ℂ) (φ : ℝ → ℂ) {ι : Type*} [Fintype ι]
    (b : ι → ℂ → ℂ) (a : ι → ℝ)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (b i) z + Complex.I * dt (b i) z + A z (b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, b i (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => ∑ i, a i • b i z) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (fun z => ∑ i, a i • b i z) z +
        Complex.I * dt (fun z => ∑ i, a i • b i z) z + A z (∑ i, a i • b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ∑ i, a i • b i (ccwLoop 1 t) = r • φ t := by
  refine ⟨?_, ?_, ?_⟩
  · exact ContDiffOn.sum fun i _ => (hb i).1.const_smul (a i)
  · intro z hz
    have hd : ∀ i, DifferentiableAt ℝ (b i) z := fun i =>
      ((hb i).1.differentiableOn (by simp)).differentiableAt
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have hF : fderiv ℝ (fun z => ∑ i, a i • b i z) z = ∑ i, a i • fderiv ℝ (b i) z := by
      refine (fderiv_fun_sum (u := Finset.univ) (A := fun i y => a i • b i y) (x := z)
        fun i _ => (hd i).const_smul (a i)).trans ?_
      exact Finset.sum_congr rfl fun i _ => fderiv_fun_const_smul (hd i) (a i)
    simp only [ds, dt, hF, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum,
      map_smul, Finset.mul_sum, mul_smul_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_add, ← smul_add]
    have := (hb i).2.1 z hz
    simp only [ds, dt] at this
    rw [this, smul_zero]
  · intro t
    choose r hr using fun i => (hb i).2.2 t
    refine ⟨∑ i, a i * r i, ?_⟩
    simp only [hr, smul_smul, Finset.sum_smul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ) (φ : ℝ → ℂ) {ι : Type*} [Fintype ι]
    (b : ι → ℂ → ℂ) (a : ι → ℝ)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (b i) z + Complex.I * dt (b i) z + A z (b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, b i (ccwLoop 1 t) = r • φ t) :
    ContDiffOn ℝ ∞ (fun z => ∑ i, a i • b i z) (closedBall 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ds (fun z => ∑ i, a i • b i z) z +
        Complex.I * dt (fun z => ∑ i, a i • b i z) z + A z (∑ i, a i • b i z) = 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ∑ i, a i • b i (ccwLoop 1 t) = r • φ t :=
  disk_riemannHilbert_sum_smul_aux A φ b a hb
