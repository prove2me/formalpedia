-- Prove2me | solution 1 for BOLDSelect.Balance.tilted_sampleMean_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:59:29.404899+00:00
-- url     : https://prove2.me/submissions/f3746da8-ab9e-4998-9eb6-3525d6b4e635

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- Chebyshev for the sample mean of `m` i.i.d. coordinates. -/
lemma cr2_cheb (G : Measure ℝ) [IsProbabilityMeasure G] (hG : MemLp id 2 G) (m : ℕ) (hm : 0 < m)
    (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => G) {y | δ ≤ |(∑ i, y i) / m - ∫ w, w ∂G|} ≤
      ENNReal.ofReal (variance id G / (m * δ ^ 2)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Q := Measure.pi fun _ : Fin m => G with hQ
  set S : (Fin m → ℝ) → ℝ := ∑ i, fun y => id (y i) with hS
  have hSapp : ∀ y, S y = ∑ i, y i := by intro y; simp [hS, Finset.sum_apply]
  have hcoord : ∀ i : Fin m, MemLp (fun y : Fin m → ℝ => id (y i)) 2 Q :=
    fun i => hG.comp_measurePreserving (measurePreserving_eval _ i)
  have hSL : MemLp S 2 Q := by
    rw [hS]; exact memLp_finset_sum' _ fun i _ => hcoord i
  set X : (Fin m → ℝ) → ℝ := fun y => (1 / (m : ℝ)) * S y with hX
  have hXL : MemLp X 2 Q := hSL.const_mul _
  have hvarS : variance S Q = m * variance id G := by
    rw [hS, variance_sum_pi (fun _ => hG)]
    simp
  have hvarX : variance X Q = variance id G / m := by
    rw [hX, variance_const_mul, hvarS]
    field_simp
  have hmeanS : Q[S] = m * ∫ w, w ∂G := by
    have hfun : S = fun y : Fin m → ℝ => ∑ i, id (y i) := by
      funext y; simp [hS, Finset.sum_apply]
    rw [hfun, integral_finset_sum _ fun i _ => (hcoord i).integrable one_le_two]
    have : ∀ i : Fin m, ∫ y, id (y i) ∂Q = ∫ w, w ∂G := by
      intro i
      have h := integral_map (μ := Q) (measurable_pi_apply i).aemeasurable
        (f := id) aestronglyMeasurable_id
      rw [(measurePreserving_eval (fun _ : Fin m => G) i).map_eq] at h
      exact h.symm
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp
  have hmeanX : Q[X] = ∫ w, w ∂G := by
    rw [hX, integral_const_mul, hmeanS]
    field_simp
  have hcheb := meas_ge_le_variance_div_sq hXL hδ
  rw [hvarX, hmeanX] at hcheb
  have hset : {y | δ ≤ |(∑ i, y i) / m - ∫ w, w ∂G|} = {y | δ ≤ |X y - ∫ w, w ∂G|} := by
    ext y
    simp only [Set.mem_setOf_eq, hX, hSapp]
    rw [one_div_mul_eq_div]
  rw [hset]
  refine hcheb.trans (le_of_eq ?_)
  congr 1
  field_simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => F.tilted (fun w => l * w))
        {y | δ ≤ |(∑ i, y i) / m - deriv (cgf id F) l|} ≤
      ENNReal.ofReal (iteratedDeriv 2 (cgf id F) l / (m * δ ^ 2)) := by
  have hint : Integrable (fun w => Real.exp (l * w)) F := by
    have h := interior_subset (s := integrableExpSet id F) hl
    exact h
  have : IsProbabilityMeasure (F.tilted (fun w => l * w)) := isProbabilityMeasure_tilted hint
  have hL : MemLp id 2 (F.tilted (fun w => l * w)) := by
    simpa using memLp_tilted_mul hl 2
  have hmean : ∫ w, w ∂(F.tilted (fun w => l * w)) = deriv (cgf id F) l := by
    simpa using integral_tilted_mul_self hl
  have hvar : variance id (F.tilted (fun w => l * w)) = iteratedDeriv 2 (cgf id F) l := by
    simpa using variance_tilted_mul hl
  have := cr2_cheb (F.tilted (fun w => l * w)) hL m hm δ hδ
  rwa [hmean, hvar] at this


