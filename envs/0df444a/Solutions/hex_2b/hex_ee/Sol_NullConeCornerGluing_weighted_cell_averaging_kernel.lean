-- Prove2me | solution 1 for NullConeCornerGluing.weighted_cell_averaging_kernel
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:19:36.777437+00:00
-- url     : https://prove2.me/submissions/17cad860-e115-4fe9-b6f8-640e032e387b

import Mathlib

open MeasureTheory
open scoped BigOperators

theorem solution
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {n : ℕ} (cell : Fin n → Set α)
    (meas : ∀ i, MeasurableSet (cell i))
    (disj : Pairwise fun i j => Disjoint (cell i) (cell j))
    (pos : ∀ i, 0 < μ.real (cell i)) (w : Fin n → ℂ) :
    let block := fun i => cell i ×ˢ cell i
    let c := fun i => w i / (μ.real (cell i) : ℂ)
    let K := fun z : α × α => ∑ i, (block i).indicator (fun _ => c i) z
    MemLp K 2 (μ.prod μ) ∧
    (∀ (i : Fin n) (x : α), x ∈ cell i → ∀ f : α → ℂ, IntegrableOn f (cell i) μ →
      (∫ y, K (x, y) * f y ∂μ) = c i * ∫ y in cell i, f y ∂μ) ∧
    (∫ z, ‖K z‖ ^ 2 ∂(μ.prod μ)) = ∑ i, ‖w i‖ ^ 2 := by
  classical
  intro block c K
  have blockMeas (i : Fin n) : MeasurableSet (block i) := (meas i).prod (meas i)
  have blockFinite (i : Fin n) : (μ.prod μ) (block i) ≠ ⊤ := by
    have hf : μ (cell i) ≠ ⊤ := by
      intro h
      simpa [measureReal_def, h] using pos i
    change (μ.prod μ) (cell i ×ˢ cell i) ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hf hf
  have pick {E : Type} [AddCommMonoid E] (v : Fin n → E) (i : Fin n) (z : α × α)
      (hz : z ∈ block i) :
      (∑ j, (block j).indicator (fun _ => v j) z) = v i := by
    rw [Finset.sum_eq_single i, Set.indicator_of_mem hz]
    · intro j _ hji
      apply Set.indicator_of_notMem
      intro hj
      exact (disj hji).notMem_of_mem_left hj.1 hz.1
    · simp
  have outside {E : Type} [AddCommMonoid E] (v : Fin n → E) (z : α × α)
      (hz : ∀ j, z ∉ block j) :
      (∑ j, (block j).indicator (fun _ => v j) z) = 0 :=
    Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hz j) _
  refine ⟨memLp_finsetSum Finset.univ (fun i _ =>
    memLp_indicator_const 2 (blockMeas i) (c i) (Or.inr (blockFinite i))), ?_, ?_⟩
  · intro i x hx f _
    calc
      _ = ∫ y, (cell i).indicator (fun t => c i * f t) y ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        by_cases hy : y ∈ cell i
        · rw [Set.indicator_of_mem hy, show K (x, y) = c i from pick c i (x, y) ⟨hx, hy⟩]
        · have miss (j : Fin n) : (x, y) ∉ block j := by
            intro hj
            by_cases hij : i = j
            · subst j
              exact hy hj.2
            · exact (disj hij).notMem_of_mem_left hx hj.1
          rw [Set.indicator_of_notMem hy, show K (x, y) = 0 from outside c (x, y) miss, zero_mul]
      _ = _ := by rw [integral_indicator (meas i), integral_const_mul]
  · have pointwise : (fun z => ‖K z‖ ^ 2) = fun z =>
        ∑ i, (block i).indicator (fun _ => ‖c i‖ ^ 2) z := by
      funext z
      by_cases h : ∃ i, z ∈ block i
      · obtain ⟨i, hi⟩ := h
        rw [show K z = c i from pick c i z hi, pick (fun j => ‖c j‖ ^ 2) i z hi]
      · have miss (j : Fin n) : z ∉ block j := fun hj => h ⟨j, hj⟩
        rw [show K z = 0 from outside c z miss, outside (fun j => ‖c j‖ ^ 2) z miss]
        simp
    rw [pointwise, integral_finsetSum Finset.univ (fun i _ =>
      (integrable_indicator_iff (blockMeas i)).2 (integrableOn_const (blockFinite i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator_const _ (blockMeas i)]
    change (μ.prod μ).real (cell i ×ˢ cell i) • ‖w i / (μ.real (cell i) : ℂ)‖ ^ 2 = ‖w i‖ ^ 2
    rw [smul_eq_mul, measureReal_prod_prod, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pos i)]
    field_simp [(pos i).ne'] <;> ring
