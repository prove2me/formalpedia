-- Prove2me | solution 1 for SFHeisGap.theorem_2_tight
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:13:16.017624+00:00
-- url     : https://prove2.me/submissions/e5cff465-2333-436e-983d-94a5d6a78b4f

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

open SFHeisGap

/-- The generating polynomial of the flattened diagonal operator `diag(λ₁, λ₂)`. -/
private lemma genPoly_flatten_diag (lam1 lam2 : ℝ) (z : Fin (1 + 1) → ℂ) :
    genPoly (flatten (Matrix.diagonal fun x : Fin 1 → Fin 2 =>
        if x 0 = 0 then (lam1 : ℂ) else (lam2 : ℂ))) z = lam1 + lam2 * z 0 * z 1 := by
  unfold genPoly
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, flatten, Matrix.diagonal_apply, funext_iff,
    Fin.forall_fin_one]
  ring

theorem solution (lam1 lam2 : ℝ) (h12 : lam2 ≤ lam1) (h2 : 0 < lam2) :
    let K : QOp 1 := Matrix.diagonal fun x => if x 0 = 0 then (lam1 : ℂ) else (lam2 : ℂ)
    let α : ℝ := lam2 / lam1
    (∀ z : Fin (1 + 1) → ℂ, genPoly (flatten K) z = (lam1 : ℂ) * (1 + (α : ℂ) * z 0 * z 1)) ∧
      genPoly (flatten K) ![Complex.I / (Real.sqrt α : ℂ), Complex.I / (Real.sqrt α : ℂ)] = 0 ∧
      IsLY (1 / Real.sqrt α) (flatten K) ∧
      (∀ r' : ℝ, 1 / Real.sqrt α < r' → ¬ IsLY r' (flatten K)) ∧
      lam2 / lam1 = (1 / Real.sqrt α) ^ (-2 : ℤ) := by
  intro K α
  have h1 : 0 < lam1 := lt_of_lt_of_le h2 h12
  have hα : 0 < α := div_pos h2 h1
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hlam : (lam1 : ℂ) * (α : ℂ) = lam2 := by
    have : lam1 * α = lam2 := by
      simp only [α]
      field_simp
    exact_mod_cast this
  -- Part 1: the closed form of the generating polynomial
  have hgen : ∀ z : Fin (1 + 1) → ℂ,
      genPoly (flatten K) z = (lam1 : ℂ) * (1 + (α : ℂ) * z 0 * z 1) := by
    intro z
    rw [genPoly_flatten_diag]
    linear_combination (z 0 * z 1) * hlam.symm
  -- the special point `z₁ = z₂ = i/√α`
  have hsC : (Real.sqrt α : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsqC : (Real.sqrt α : ℂ) ^ 2 = (α : ℂ) := by exact_mod_cast hsq
  have hzero : genPoly (flatten K)
      ![Complex.I / (Real.sqrt α : ℂ), Complex.I / (Real.sqrt α : ℂ)] = 0 := by
    rw [hgen]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (α : ℂ) * (Complex.I / (Real.sqrt α : ℂ)) * (Complex.I / (Real.sqrt α : ℂ)) = -1 := by
      have hαC : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
      have e : (α : ℂ) * (Complex.I / (Real.sqrt α : ℂ)) * (Complex.I / (Real.sqrt α : ℂ)) =
          (α : ℂ) * (Complex.I * Complex.I) / ((Real.sqrt α : ℂ) ^ 2) := by ring
      rw [e, Complex.I_mul_I, hsqC]
      field_simp
    rw [this]
    ring
  have hnormI : ‖Complex.I / (Real.sqrt α : ℂ)‖ = 1 / Real.sqrt α := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine ⟨hgen, hzero, ?_, ?_, ?_⟩
  · -- Part 3: no zero in the open polydisk of radius `1/√α`
    intro z hz
    rw [hgen]
    have hz0 := hz 0
    have hz1 := hz 1
    have hprod : ‖(α : ℂ) * z 0 * z 1‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
      have ha0 : 0 ≤ ‖z 0‖ := norm_nonneg _
      have ha1 : 0 ≤ ‖z 1‖ := norm_nonneg _
      have hlt : ‖z 0‖ * ‖z 1‖ < 1 / Real.sqrt α * (1 / Real.sqrt α) :=
        mul_lt_mul'' hz0 hz1 ha0 ha1
      have heq : 1 / Real.sqrt α * (1 / Real.sqrt α) = 1 / α := by
        rw [div_mul_div_comm, one_mul, ← sq, hsq]
      rw [heq] at hlt
      calc α * ‖z 0‖ * ‖z 1‖ = α * (‖z 0‖ * ‖z 1‖) := by ring
        _ < α * (1 / α) := mul_lt_mul_of_pos_left hlt hα
        _ = 1 := by field_simp
    have hne : (1 : ℂ) + (α : ℂ) * z 0 * z 1 ≠ 0 := by
      intro h
      have : (α : ℂ) * z 0 * z 1 = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at hprod
      exact lt_irrefl _ hprod
    have hl1 : (lam1 : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    exact mul_ne_zero hl1 hne
  · -- Part 4: for any larger radius the special point is a zero inside the polydisk
    intro r' hr' hLY
    apply hLY ![Complex.I / (Real.sqrt α : ℂ), Complex.I / (Real.sqrt α : ℂ)]
    · intro j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> rw [hnormI] <;> exact hr'
    · exact hzero
  · -- Part 5: `λ₂/λ₁ = α = r^{-2}` with `r = 1/√α`
    rw [_root_.zpow_neg, one_div, _root_.inv_zpow, inv_inv]
    norm_cast
    rw [hsq]
