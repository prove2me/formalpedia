-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_expectation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:37.713944+00:00
-- url     : https://prove2.me/submissions/361e84cf-ac75-4ec5-85bb-2e13a9bc9dc2

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_f9.hex_14.Thm_QuantumOnePCA369_PauliPCA_pauli_measurement_projections
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.PBaux
open QuantumOnePCA369.PauliPCA
lemma proj_trace_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (P ρ : Matrix ι ι ℂ)
    (hPP : P * P = P) (hPh : Pᴴ = P) (hρ : ρ.PosSemidef) : 0 ≤ (P * ρ).trace := by
  have h1 : (P * ρ).trace = (Pᴴ * ρ * P).trace := by
    rw [hPh]
    nth_rewrite 1 [← hPP]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h1]
  exact (hρ.conjTranspose_mul_mul_same P).trace_nonneg
theorem pauli_expectation_bound {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : ρ.PosSemidef) :
    (pauli x z * ρ).trace.im = 0 ∧ |(pauli x z * ρ).trace.re| ≤ ρ.trace.re := by
  obtain ⟨hproj, hsum1, hexp⟩ := pauli_measurement_projections x z ρ
  set P : ZMod 2 → Matrix (Bits n) (Bits n) ℂ := fun y => (1 / 2 : ℂ) • (1 + sgn y • pauli x z)
  have hnn : ∀ y, 0 ≤ (P y * ρ).trace := fun y => proj_trace_nonneg _ _ (hproj y).1 (hproj y).2 hρ
  have h2 : ∀ g : ZMod 2 → ℂ, ∑ w : ZMod 2, g w = g 0 + g 1 := fun g => Fin.sum_univ_two g
  have h2M : ∀ g : ZMod 2 → Matrix (Bits n) (Bits n) ℂ, ∑ w : ZMod 2, g w = g 0 + g 1 :=
    fun g => Fin.sum_univ_two g
  have s0 : sgn 0 = 1 := by simp [sgn]
  have s1 : sgn 1 = -1 := by simp [sgn, show (1 : ZMod 2).val = 1 from rfl]
  rw [h2, s0, s1] at hexp
  rw [h2M] at hsum1
  have htr : ρ.trace = (P 0 * ρ).trace + (P 1 * ρ).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul]
    change ρ.trace = ((P 0 + P 1) * ρ).trace
    rw [hsum1, Matrix.one_mul]
  have e : (pauli x z * ρ).trace = (P 0 * ρ).trace - (P 1 * ρ).trace := by
    have hP0 : (P 0 * ρ).trace = (((1 / 2 : ℂ) • (1 + (1 : ℂ) • pauli x z)) * ρ).trace := by
      simp only [P, s0]
    have hP1 : (P 1 * ρ).trace = (((1 / 2 : ℂ) • (1 + (-1 : ℂ) • pauli x z)) * ρ).trace := by
      simp only [P, s1]
    rw [hP0, hP1, ← hexp]; ring
  have a0 := hnn 0
  have a1 := hnn 1
  rw [Complex.nonneg_iff] at a0 a1
  refine ⟨?_, ?_⟩
  · rw [e, Complex.sub_im, ← a0.2, ← a1.2]; simp
  · rw [e, htr, Complex.sub_re, Complex.add_re, abs_le]
    constructor <;> linarith [a0.1, a1.1]
end QuantumOnePCA369.PauliPCA.PBaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ), ρ.PosSemidef → (pauli x z * ρ).trace.im = 0 ∧ |(pauli x z * ρ).trace.re| ≤ ρ.trace.re := by
  intro n x z ρ hρ
  exact QuantumOnePCA369.PauliPCA.PBaux.pauli_expectation_bound x z ρ hρ
