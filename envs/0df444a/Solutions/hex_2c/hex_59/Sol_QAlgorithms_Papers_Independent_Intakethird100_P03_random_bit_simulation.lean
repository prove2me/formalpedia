-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.random_bit_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:20:29.819752+00:00
-- url     : https://prove2.me/submissions/98233628-941e-4f77-89c0-81bd6ca45f41

import Definitions.hex_59.hex_a7.Def_QAlgorithms_Papers_Independent_Intakethird100_P03
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate Matrix

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P03

private theorem bell_coordinate (a b : Bool) :
    randomBitBell (a, b) = if a = b then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by
  cases a <;> cases b <;>
    simp [randomBitBell, act, tensorVec, ket, cnot, hadamard,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem solution :
    randomBitBell = ((Real.sqrt 2)⁻¹ : ℂ) • (ket (false, false) + ket (true, true)) ∧
    IsState randomBitBell ∧
    traceRight (pureDensity randomBitBell) =
      Matrix.diagonal (fun _ : Bool => (1 / 2 : ℂ)) := by
  have hc : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcc : ((Real.sqrt 2)⁻¹ : ℂ) * conj ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hcc' : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    simpa using hcc
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    cases a <;> cases b <;> simp [bell_coordinate, ket]
  · change ‖randomBitBell‖ = 1
    have hsq : ‖randomBitBell‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      norm_num [Fintype.sum_prod_type, bell_coordinate, hc]
    nlinarith [norm_nonneg randomBitBell]
  · ext a b
    cases a <;> cases b <;>
      simp [traceRight, pureDensity, bell_coordinate, hcc']
