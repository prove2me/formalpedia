-- Prove2me | solution 1 for MultiunitProphetEVT.binomial_count_pi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:24.448064+00:00
-- url     : https://prove2.me/submissions/c80a3ef1-262c-49c4-9bcb-a7f8a9a738fa

import Mathlib

open MeasureTheory ProbabilityTheory

open Classical in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (A : Set ℝ)
    (hA : MeasurableSet A) (f : ℕ → ℝ) :
    ∫ x, f ((Finset.univ.filter (fun i : Fin n => x i ∈ A)).card)
        ∂(Measure.pi fun _ : Fin n => μ) =
      ∑ m ∈ Finset.range (n + 1),
        f m * (n.choose m : ℝ) * (μ.real A) ^ m * (1 - μ.real A) ^ (n - m) := by
  classical
  set P := Measure.pi fun _ : Fin n => μ with hP
  set E : Finset (Fin n) → Set (Fin n → ℝ) :=
    fun S => Set.univ.pi (fun i => if i ∈ S then A else Aᶜ) with hEdef
  have hE : ∀ (S : Finset (Fin n)) (x : Fin n → ℝ),
      x ∈ E S ↔ Finset.univ.filter (fun i => x i ∈ A) = S := by
    intro S x
    simp only [hEdef, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := h i
      by_cases hiS : i ∈ S
      · simp only [hiS, if_true] at hi; simp [hi, hiS]
      · simp only [hiS, if_false, Set.mem_compl_iff] at hi; simp [hi, hiS]
    · intro h i
      have : i ∈ S ↔ x i ∈ A := by rw [← h]; simp
      by_cases hiS : i ∈ S
      · simp only [hiS, if_true]; exact this.mp hiS
      · simp only [hiS, if_false, Set.mem_compl_iff]; exact fun hx => hiS (this.mpr hx)
  have hmeasE : ∀ S, MeasurableSet (E S) := fun S =>
    MeasurableSet.univ_pi (fun i => by
      by_cases hiS : i ∈ S
      · simp only [hiS, if_true]; exact hA
      · simp only [hiS, if_false]; exact hA.compl)
  have hPE : ∀ S : Finset (Fin n), P.real (E S) =
      μ.real A ^ S.card * (1 - μ.real A) ^ (n - S.card) := by
    intro S
    rw [measureReal_def, hP, hEdef]
    simp only
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    have h1 : ∀ i : Fin n, (μ (if i ∈ S then A else Aᶜ)).toReal =
        if i ∈ S then μ.real A else 1 - μ.real A := by
      intro i
      by_cases hiS : i ∈ S
      · simp [hiS, measureReal_def]
      · simp only [hiS, if_false]
        rw [← measureReal_def, measureReal_compl hA, probReal_univ]
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · congr 1; ext i; simp
    · have : Finset.univ.filter (fun i : Fin n => ¬ i ∈ S) = Sᶜ := by ext i; simp
      rw [this, Finset.card_compl, Fintype.card_fin]
  have hpt : ∀ x : Fin n → ℝ, f ((Finset.univ.filter (fun i => x i ∈ A)).card) =
      ∑ S : Finset (Fin n), (E S).indicator (fun _ => f S.card) x := by
    intro x
    rw [Finset.sum_eq_single (Finset.univ.filter (fun i => x i ∈ A))]
    · rw [Set.indicator_of_mem ((hE _ x).mpr rfl)]
    · intro S _ hS
      rw [Set.indicator_of_notMem]
      intro hx
      exact hS ((hE S x).mp hx).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpt]
  rw [integral_finset_sum]
  · simp_rw [integral_indicator (hmeasE _), setIntegral_const, smul_eq_mul, hPE]
    have hU : (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset :=
      Finset.powerset_univ.symm
    rw [hU]
    have := Finset.sum_powerset_apply_card
      (fun m => μ.real A ^ m * (1 - μ.real A) ^ (n - m) * f m) (x := (Finset.univ : Finset (Fin n)))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    rw [this]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [nsmul_eq_mul]
    ring
  · intro S _
    exact (integrable_const _).indicator (hmeasE S)
