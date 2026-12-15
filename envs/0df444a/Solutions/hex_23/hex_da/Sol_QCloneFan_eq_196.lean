-- Prove2me | solution 1 for QCloneFan.eq_196
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:22:06.780918+00:00
-- url     : https://prove2.me/submissions/e50e40a9-5d68-40f0-bff1-f14123e21c87

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

open Matrix QCloneFan
open scoped ComplexConjugate

theorem solution (φ : ℝ) :
    let ψ := equator φ
    let i₀ : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
      (if p = ((0, 0), 0) then (1 / Real.sqrt 2 : ℂ) else 0) +
        (if p.1.1 ≠ p.1.2 ∧ p.2 = 1 then (1 / 2 : ℂ) else 0)
    let i₁ : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p =>
      (if p = ((1, 1), 1) then (1 / Real.sqrt 2 : ℂ) else 0) +
        (if p.1.1 ≠ p.1.2 ∧ p.2 = 0 then (1 / 2 : ℂ) else 0)
    let v : (Fin 2 × Fin 2) × Fin 2 → ℂ := fun p => ψ 0 * i₀ p + ψ 1 * i₁ p
    let ρ := QAlgorithms.traceRight (ketbra v v)
    let e₀ : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0
    let e₁ : Fin 2 × Fin 2 → ℂ := fun p =>
      (if p = (1, 0) then (1 / Real.sqrt 2 : ℂ) else 0) + (if p = (0, 1) then (1 / Real.sqrt 2 : ℂ) else 0)
    let w : Fin 2 × Fin 2 → ℂ := fun p => ψ 0 * e₀ p + ψ 1 * e₁ p
    let R195 : Matrix (Fin 2) (Fin 2) ℂ :=
      !![1 / 2, Complex.exp (-(φ * Complex.I)) / Real.sqrt 8;
        Complex.exp (φ * Complex.I) / Real.sqrt 8, 1 / 2]
    let R196 : Matrix (Fin 2) (Fin 2) ℂ :=
      !![3 / 4, Complex.exp (-(φ * Complex.I)) / Real.sqrt 8;
        Complex.exp (φ * Complex.I) / Real.sqrt 8, 1 / 4]
    let F : ℂ := ((1 / 2 + Real.sqrt (1 / 8) : ℝ) : ℂ)
    QAlgorithms.traceRight ρ = R195 ∧ QAlgorithms.traceLeft ρ = R195 ∧
    R195 = (1 / Real.sqrt 2 : ℂ) • ketbra ψ ψ +
      ((1 / 2 - Real.sqrt (1 / 8) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    QAlgorithms.traceRight (ketbra w w) = R196 ∧ QAlgorithms.traceLeft (ketbra w w) = R196 ∧
    expect R195 ψ = F ∧ expect R196 ψ = F := by
  intro ψ i₀ i₁ v ρ e₀ e₁ w R195 R196 F
  set E := Complex.exp (φ * Complex.I) with hEdef
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) with hsdef
  have hE : conj E * E = 1 := by
    rw [hEdef, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  have hEc : Complex.exp (-(φ * Complex.I)) = conj E := by
    rw [hEdef, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have h2 : s ^ 2 = 2 := by
    rw [hsdef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  have hs0 : s ≠ 0 := by simp [hsdef]
  have hsc : conj s = s := by simp [hsdef, Complex.conj_ofReal]
  have h8 : ((Real.sqrt 8 : ℝ) : ℂ) = 2 * s := by
    rw [hsdef, show (8:ℝ) = 2^2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; push_cast; ring
  have h18 : Real.sqrt (1 / 8) = 1 / Real.sqrt 8 := by
    rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_one]
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEi : conj E = E⁻¹ := eq_inv_of_mul_eq_one_left hE
  have h3 : s ^ 3 = 2 * s := by rw [pow_succ, h2]
  have h4 : s ^ 4 = 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, h2]; norm_num
  have h5 : s ^ 5 = 4 * s := by rw [pow_succ, h4]
  have h6 : s ^ 6 = 8 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, h2]; norm_num
  have hψ0 : ψ 0 = 1 / s := by simp [ψ, equator, hsdef]
  have hψ1 : ψ 1 = E / s := by simp [ψ, equator, hsdef, hEdef]
  have hv : ∀ a b c : Fin 2, v ((a, b), c) =
      ψ 0 * ((if ((a, b), c) = (((0:Fin 2), (0:Fin 2)), (0:Fin 2)) then 1 / s else 0) +
        (if a ≠ b ∧ c = 1 then 1 / 2 else 0)) +
      ψ 1 * ((if ((a, b), c) = (((1:Fin 2), (1:Fin 2)), (1:Fin 2)) then 1 / s else 0) +
        (if a ≠ b ∧ c = 0 then 1 / 2 else 0)) := fun a b c => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QAlgorithms.traceRight, ρ, hv, ketbra, Fin.sum_univ_two, hψ0, hψ1, R195, hEc, h8,
        map_div₀, hsc, map_ofNat, hEi, ← hEdef]
    all_goals field_simp
    all_goals ring_nf
    all_goals try simp only [h2, h3, h4, h5, h6]
    all_goals ring_nf
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QAlgorithms.traceLeft, ρ, QAlgorithms.traceRight, hv, ketbra, Fin.sum_univ_two, hψ0, hψ1, R195, hEc, h8,
        map_div₀, hsc, map_ofNat, hEi, ← hEdef]
    all_goals field_simp
    all_goals ring_nf
    all_goals try simp only [h2, h3, h4, h5, h6]
    all_goals ring_nf
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R195, ketbra, hψ0, hψ1, hEc, h8, h18, map_div₀, hsc, hEi, ← hEdef, Matrix.one_apply]
    all_goals field_simp
    all_goals ring_nf
    all_goals try simp only [h2, h3, h4, h5, h6]
    all_goals ring_nf
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QAlgorithms.traceRight, w, e₀, e₁, ← hsdef, ketbra, Fin.sum_univ_two, hψ0, hψ1, R196, hEc, h8,
        map_div₀, hsc, map_ofNat, hEi, ← hEdef]
    all_goals field_simp
    all_goals ring_nf
    all_goals try simp only [h2, h3, h4, h5, h6]
    all_goals ring_nf
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QAlgorithms.traceLeft, w, e₀, e₁, ← hsdef, ketbra, Fin.sum_univ_two, hψ0, hψ1, R196, hEc, h8,
        map_div₀, hsc, map_ofNat, hEi, ← hEdef]
    all_goals field_simp
    all_goals ring_nf
    all_goals try simp only [h2, h3, h4, h5, h6]
    all_goals ring_nf
  · simp [expect, braket, R195, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hψ0, hψ1, hEc, h8,
      F, h18, map_div₀, hsc, hEi, ← hEdef]
    all_goals field_simp
    all_goals ring_nf
    all_goals try simp only [h2, h3, h4, h5, h6]
    all_goals ring_nf
  · simp [expect, braket, R196, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hψ0, hψ1, hEc, h8,
      F, h18, map_div₀, hsc, hEi, ← hEdef]
    all_goals field_simp
    all_goals ring_nf
    all_goals try simp only [h2, h3, h4, h5, h6]
    all_goals ring_nf
