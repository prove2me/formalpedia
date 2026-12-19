-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_cordon_per_entry_trips_increase
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:15:14.697949+00:00
-- url     : https://prove2.me/submissions/cba30419-0953-4ad9-8070-caf8526c7a6b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_8f.hex_c0.Thm_CarbonPricingTraffic_section_1_2_dafermos_affine_potential

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.1 : Fin 2) = 0 then
        (if (ip.2 : Fin 2) = 0 then 0 else x ⟨0, 1⟩ + 2 * x ⟨1, 0⟩)
      else (if (ip.2 : Fin 2) = 0 then 2 * x ⟨0, 1⟩ + 5 * x ⟨1, 0⟩ else 1)
    let n : N.Path → ℝ := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 2 else 1)
      else (if (ip.2 : Fin 2) = 0 then 0 else 1)
    let m : N.Path → ℝ := fun ip =>
      if (ip.1 : Fin 2) = 0 then 1 else (if (ip.2 : Fin 2) = 0 then 0 else 1)
    let x₁ : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 1 else 0)
      else (if (ip.2 : Fin 2) = 0 then 1 / 3 else 2 / 3)
    let x₂ : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    (∃ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ τ) ∧
      x₁ ∈ N.WE1 τ n (2 / 3) ∧ x₂ ∈ N.WE1 τ n 1 ∧
      N.G1 n x₁ = 8 / 3 ∧ N.G1 n x₂ = 2 ∧ N.G1 m x₁ = 5 / 3 ∧ N.G1 m x₂ = 2 := by
  intro N τ n m x₁ x₂
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨0, 0⟩ + f ⟨0, 1⟩ + f ⟨1, 0⟩ + f ⟨1, 1⟩ := by
    intro f
    rw [Fintype.sum_sigma]
    show ∑ i : Fin 2, ∑ p : Fin 2, f ⟨i, p⟩ = _
    simp only [Fin.sum_univ_two]; ring
  have f10 : ¬((1 : Fin 2) = 0) := by decide
  -- the potential, via Dafermos
  let A : N.Path → N.Path → ℝ := fun p q =>
    if (p.1 : Fin 2) = 0 ∧ (p.2 : Fin 2) = 1 then
      (if (q.1 : Fin 2) = 0 ∧ (q.2 : Fin 2) = 1 then 1
        else if (q.1 : Fin 2) = 1 ∧ (q.2 : Fin 2) = 0 then 2 else 0)
    else if (p.1 : Fin 2) = 1 ∧ (p.2 : Fin 2) = 0 then
      (if (q.1 : Fin 2) = 0 ∧ (q.2 : Fin 2) = 1 then 2
        else if (q.1 : Fin 2) = 1 ∧ (q.2 : Fin 2) = 0 then 5 else 0)
    else 0
  let b : N.Path → ℝ := fun p => if (p.1 : Fin 2) = 1 ∧ (p.2 : Fin 2) = 1 then 1 else 0
  have hsym : ∀ p q, A p q = A q p := by
    rintro ⟨i, p⟩ ⟨j, q⟩
    fin_cases i <;> fin_cases p <;> fin_cases j <;> fin_cases q <;> simp [A]
  have hpsd : ∀ v : N.Flow, 0 ≤ ∑ p, ∑ q, v p * A p q * v q := by
    intro v
    rw [hsum]; simp only [hsum]
    simp [A]
    nlinarith [sq_nonneg (v ⟨0, 1⟩ + 2 * v ⟨1, 0⟩), sq_nonneg (v ⟨1, 0⟩)]
  have hD := section_1_2_dafermos_affine_potential N A b hsym hpsd
  have hcτ : (fun x p => ∑ q, A p q * x q + b p) = τ := by
    funext x ⟨i, p⟩
    rw [hsum]
    fin_cases i <;> fin_cases p <;> simp [A, b, τ] <;> try ring
  have hWE : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single n) (fun _ => t) x ip = τ x ip + t * n ip := by
    intro t x ip
    simp [Inst.pricedCost, Inst.single]
  have hfeas : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 →
      x ⟨1, 0⟩ + x ⟨1, 1⟩ = 1 → x ∈ N.feasible := by
    intro x h0 h1 h2
    refine ⟨h0, fun i => ?_⟩
    show ∑ p : Fin 2, x ⟨i, p⟩ = 1
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact h1
    · exact h2
  refine ⟨⟨_, by rw [← hcτ]; exact hD.2.1⟩, ⟨hfeas x₁ ?_ ?_ ?_, ?_⟩, ⟨hfeas x₂ ?_ ?_ ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> norm_num [x₁]
  · norm_num [x₁]
  · norm_num [x₁, f10]
  · intro i p q hp
    rw [hWE, hWE]
    revert hp; fin_cases i <;> fin_cases p <;> fin_cases q <;> norm_num [x₁, τ, n, f10]
  · rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> norm_num [x₂]
  · norm_num [x₂]
  · norm_num [x₂, f10]
  · intro i p q hp
    rw [hWE, hWE]
    revert hp; fin_cases i <;> fin_cases p <;> fin_cases q <;> norm_num [x₂, τ, n, f10]
  · unfold Inst.G1; rw [hsum]; norm_num [x₁, n, f10]
  · unfold Inst.G1; rw [hsum]; norm_num [x₂, n, f10]
  · unfold Inst.G1; rw [hsum]; norm_num [x₁, m, f10]
  · unfold Inst.G1; rw [hsum]; norm_num [x₂, m, f10]
