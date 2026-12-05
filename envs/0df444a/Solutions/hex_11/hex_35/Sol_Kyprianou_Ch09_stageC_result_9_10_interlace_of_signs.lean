-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_interlace_of_signs
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T07:23:08.769766+00:00
-- url     : https://prove2.me/submissions/a8516dee-d6cd-4d50-9bd9-7d5affc452a2

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

open Kyprianou.Ch09

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hQ : B1.AppellPolynomialFamily μ Y n Q)
    (hsign : ∀ j : ℕ, 1 ≤ j → j ≤ n → (Q j).eval 0 ≤ 0),
    ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t → 0 < (Q (n - 1)).eval t := by
  intro Ω _ μ _ Y n Q hn hQ hsign
  obtain ⟨hQ0, hLad, hCent⟩ := hQ
  have hsign0 : ∀ j : ℕ, 1 ≤ j → j ≤ n → (Q j).eval 0 ≤ 0 := hsign
  have hder : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Q k).derivative = Polynomial.C (k : ℝ) * Q (k - 1) := by
    intro k hk1 hkn
    have h := hLad (k - 1) (by omega)
    have e : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel]
    rw [Nat.sub_add_cancel hk1, e] at h
    exact h
  -- Single-crossing on [0, ∞) for the evals: negativity propagates leftwards.
  have hSC : ∀ k : ℕ, k ≤ n →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → (Q k).eval t ≤ 0 → (Q k).eval s ≤ 0 := by
    intro k
    induction k with
    | zero =>
      intro _ s t _ _ ht
      have h1 : (Q 0).eval t = 1 := by simp [hQ0]
      linarith
    | succ k ih =>
      intro hkn s t hs hst ht
      have ih' := ih (by omega)
      have hderiv : ∀ u : ℝ, deriv (fun x => (Q (k + 1)).eval x) u =
          ((k + 1 : ℕ) : ℝ) * (Q k).eval u := by
        intro u
        have h := hder (k + 1) (by omega) hkn
        rw [Nat.add_sub_cancel] at h
        have h2 : deriv (fun x => (Q (k + 1)).eval x) u =
            (Q (k + 1)).derivative.eval u := Polynomial.deriv _
        rw [h2, h]
        simp [Polynomial.eval_mul, Polynomial.eval_C]
      by_cases hks : (Q k).eval s ≤ 0
      · -- (Q k).eval ≤ 0 on [0, s]: (Q (k+1)).eval is antitone there.
        have hnn : ∀ u ∈ interior (Set.Icc 0 s),
            deriv (fun x => (Q (k + 1)).eval x) u ≤ 0 := by
          intro u hu
          have huI : u ∈ Set.Icc (0 : ℝ) s := interior_subset hu
          have hku : (Q k).eval u ≤ 0 := ih' u s huI.1 huI.2 hks
          rw [hderiv u]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hku
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
          (Q (k + 1)).continuous.continuousOn
          (Q (k + 1)).differentiable.differentiableOn hnn
        have hle : (Q (k + 1)).eval s ≤ (Q (k + 1)).eval 0 :=
          hanti (Set.mem_Icc.mpr ⟨le_refl 0, hs⟩)
            (Set.mem_Icc.mpr ⟨hs, le_refl s⟩) hs
        exact le_trans hle (hsign0 (k + 1) (by omega) hkn)
      · -- (Q k).eval ≥ 0 on [s, t]: (Q (k+1)).eval is monotone there.
        have hkpos : 0 < (Q k).eval s := lt_of_not_ge hks
        have hnn : ∀ u ∈ interior (Set.Icc s t),
            0 ≤ deriv (fun x => (Q (k + 1)).eval x) u := by
          intro u hu
          have huI : u ∈ Set.Icc s t := interior_subset hu
          have hku : 0 ≤ (Q k).eval u := by
            by_contra hcon
            push_neg at hcon
            have hle := ih' s u hs huI.1 (le_of_lt hcon)
            linarith
          rw [hderiv u]
          exact mul_nonneg (by positivity) hku
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s t)
          (Q (k + 1)).continuous.continuousOn
          (Q (k + 1)).differentiable.differentiableOn hnn
        exact le_trans (hmono (Set.mem_Icc.mpr ⟨le_refl s, hst⟩)
          (Set.mem_Icc.mpr ⟨hst, le_refl t⟩) hst) ht
  -- Conclusion: interlacing at t.
  intro t ht0 htpos
  by_contra hcon
  push_neg at hcon
  have hneg : ∀ u ∈ Set.Icc 0 t, (Q (n - 1)).eval u ≤ 0 :=
    fun u hu => hSC (n - 1) (by omega) u t hu.1 hu.2 hcon
  have hderiv : ∀ u : ℝ, deriv (fun x => (Q n).eval x) u =
      (n : ℝ) * (Q (n - 1)).eval u := by
    intro u
    have h := hder n hn le_rfl
    have h2 : deriv (fun x => (Q n).eval x) u =
        (Q n).derivative.eval u := Polynomial.deriv _
    rw [h2, h]
    simp [Polynomial.eval_mul, Polynomial.eval_C]
  have hnn : ∀ u ∈ interior (Set.Icc 0 t),
      deriv (fun x => (Q n).eval x) u ≤ 0 := by
    intro u hu
    have huI : u ∈ Set.Icc 0 t := interior_subset hu
    rw [hderiv u]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hneg u huI)
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (Q n).continuous.continuousOn (Q n).differentiable.differentiableOn hnn
  have hle : (Q n).eval t ≤ (Q n).eval 0 :=
    hanti (Set.mem_Icc.mpr ⟨le_refl 0, ht0⟩)
      (Set.mem_Icc.mpr ⟨ht0, le_refl t⟩) ht0
  have h0 := hsign0 n hn le_rfl
  linarith
