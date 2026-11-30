-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_vote_margin_bound_finite_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:59.432092+00:00
-- url     : https://prove2.me/submissions/96322981-28b5-4143-bde0-1345b7fbbf75

import Theorems.hex_3a.hex_ce.Thm_FoundationsML_MultiClass_multiclass_vote_margin_bound_finite_uniform_N

open Classical MeasureTheory Finset in
theorem solution {X L J : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype J] [Nonempty J]
    (hJ : 2 ≤ Fintype.card J)
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : J → X → L → ℝ) (hh : ∀ j x l, h j x l = 0 ∨ h j x l = 1)
    (hmeas : ∀ j l, Measurable fun x => h j x l)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ →
        D.real {z | ∑ j, a j * h j z.1 z.2 - (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
            (fun l => ∑ j, a j * h j z.1 l) ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i => ∑ j, a j * h j (S i).1 (S i).2 -
            (univ.erase (S i).2).sup' univ_nontrivial.erase_nonempty
              (fun l => ∑ j, a j * h j (S i).1 l) ≤ θ).card : ℝ) +
          Real.sqrt (Real.log (Fintype.card J) / m) +
          Real.sqrt (Real.log (
            (max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
              Real.log (Fintype.card J))⌉₊ : ℕ) *
            ((max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
              Real.log (Fintype.card J))⌉₊ : ℕ) + 1) ^ 2 * Fintype.card J ^
            (max 1 ⌈4 / θ ^ 2 * Real.log (m * (Fintype.card L : ℝ) ^ 2 /
              Real.log (Fintype.card J))⌉₊) / δ) / (2 * m)) := by
  obtain ⟨E, hEm, hEp, hEb⟩ := FoundationsML.MultiClass.multiclass_vote_margin_bound_finite_uniform_N
    D h hh hmeas m hm δ hδ
  refine ⟨E, hEm, hEp, fun S hS a ha0 ha1 θ hθ => ?_⟩
  set k : ℝ := ((Fintype.card L : ℕ) : ℝ) with hk
  set lH : ℝ := Real.log ((Fintype.card J : ℕ) : ℝ) with hlH
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast Fintype.card_pos
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlH0 : 0 < lH := Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card J))
  set Lg : ℝ := Real.log (m * k ^ 2 / lH) with hLg
  set N : ℕ := max 1 ⌈4 / θ ^ 2 * Lg⌉₊ with hN
  have hN1 : 0 < N := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb := hEb S hS a ha0 ha1 θ hθ N hN1
  have hNge : 4 / θ ^ 2 * Lg ≤ N := by
    calc 4 / θ ^ 2 * Lg ≤ (⌈4 / θ ^ 2 * Lg⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ N := by exact_mod_cast le_max_right _ _
  have hsamp : k * Real.exp (-(N * θ ^ 2 / 8)) ≤ Real.sqrt (lH / m) := by
    have h1 : Real.exp (-(N * θ ^ 2 / 8)) ≤ Real.exp (-(Lg / 2)) := by
      apply Real.exp_le_exp.2
      have : Lg / 2 ≤ N * θ ^ 2 / 8 := by
        have hθ2 : 0 < θ ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right hNge hθ2.le
        have e : 4 / θ ^ 2 * Lg * θ ^ 2 = 4 * Lg := by field_simp
        rw [e] at this
        linarith
      linarith
    have h2 : Real.exp (-(Lg / 2)) = Real.sqrt (lH / (m * k ^ 2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      congr 1
      rw [show lH / (m * k ^ 2) = (m * k ^ 2 / lH)⁻¹ by rw [inv_div], Real.log_inv, hLg]
      ring
    have h3 : k * Real.sqrt (lH / (m * k ^ 2)) = Real.sqrt (lH / m) := by
      rw [show lH / (m * k ^ 2) = (lH / m) / k ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq hk0.le]
      field_simp
    calc k * Real.exp (-(N * θ ^ 2 / 8)) ≤ k * Real.exp (-(Lg / 2)) :=
          mul_le_mul_of_nonneg_left h1 hk0.le
      _ = Real.sqrt (lH / m) := by rw [h2, h3]
  linarith
