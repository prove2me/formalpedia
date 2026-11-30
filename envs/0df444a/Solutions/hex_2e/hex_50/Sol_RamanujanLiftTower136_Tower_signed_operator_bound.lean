-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.signed_operator_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:40:06.544251+00:00
-- url     : https://prove2.me/submissions/f4d997ab-eddb-4a72-8f28-a393b8aa86e0

import Mathlib

namespace RLT136BB

def sg (b : Bool) : ℝ := if b then -1 else 1

theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg]

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem sum_sg {V : Type} [Fintype V] (h : V → ℝ) : ∑ x : V × Bool, sg x.2 * h x.1 = 0 := by
  rw [Fintype.sum_prod_type]; simp [sg]

/-- Prop 6.2: the Ramanujan bound for the lifted graph on mean-zero functions gives the bound
for the signed operator `B`. -/
theorem signed_bound {V : Type} [Fintype V] {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool)
    (σ : ℝ)
    (hR : ∀ H : V × Bool → ℝ, ∑ x, H x = 0 →
      |∑ x, H x * ∑ j, H (f j x.1, xor x.2 (β x.1 j))| ≤ σ * ∑ x, H x ^ 2)
    (h : V → ℝ) :
    |∑ t, h t * ∑ j, sg (β t j) * h (f j t)| ≤ σ * ∑ t, h t ^ 2 := by
  have h1 := hR (fun x => sg x.2 * h x.1) (sum_sg h)
  have e1 : ∑ x : V × Bool, sg x.2 * h x.1 * ∑ j, sg (xor x.2 (β x.1 j)) * h (f j x.1) =
      2 * ∑ t, h t * ∑ j, sg (β t j) * h (f j t) := by
    have : ∀ x : V × Bool, sg x.2 * h x.1 * ∑ j, sg (xor x.2 (β x.1 j)) * h (f j x.1) =
        h x.1 * ∑ j, sg (β x.1 j) * h (f j x.1) := by
      intro x
      simp only [sg_xor, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := sg_sq x.2
      linear_combination (h x.1 * sg (β x.1 j) * h (f j x.1)) * this
    simp only [this]
    rw [Fintype.sum_prod_type]; simp [two_mul, Finset.sum_add_distrib]
  have e2 : ∑ x : V × Bool, (sg x.2 * h x.1) ^ 2 = 2 * ∑ t, h t ^ 2 := by
    have : ∀ x : V × Bool, (sg x.2 * h x.1) ^ 2 = h x.1 ^ 2 := by
      intro x; have := sg_sq x.2; linear_combination (h x.1 ^ 2) * this
    simp only [this]
    rw [Fintype.sum_prod_type]; simp [two_mul, Finset.sum_add_distrib]
  simp only at h1
  rw [e1, e2, abs_mul, abs_two] at h1
  linarith

end RLT136BB

theorem solution :
    ∀ {V : Type} [Fintype V] {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool) (σ : ℝ),
      (∀ H : V × Bool → ℝ, ∑ x, H x = 0 →
        |∑ x, H x * ∑ j, H (f j x.1, xor x.2 (β x.1 j))| ≤ σ * ∑ x, H x ^ 2) →
      (∀ h : V → ℝ, ∑ x : V × Bool, (if x.2 then (-1 : ℝ) else 1) * h x.1 = 0) ∧
      (∀ h : V → ℝ,
        |∑ t, h t * ∑ j, (if β t j then (-1 : ℝ) else 1) * h (f j t)| ≤ σ * ∑ t, h t ^ 2) := by
  intro V _ d f β σ hR
  exact ⟨fun h => RLT136BB.sum_sg h, fun h => RLT136BB.signed_bound f β σ hR h⟩
