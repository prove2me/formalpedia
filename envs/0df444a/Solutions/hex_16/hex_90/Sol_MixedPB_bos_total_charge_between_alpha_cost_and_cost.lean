-- Prove2me | solution 1 for MixedPB.bos_total_charge_between_alpha_cost_and_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:14.596817+00:00
-- url     : https://prove2.me/submissions/6931461d-f657-4b40-801d-ea627b5c8378

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (p : P) (α ρ : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    (haff : α * I.cost p = ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p)) :
    α * I.cost p ≤ ∑ i ∈ supporters I p, (b i - max 0 (b i - ρ * I.cost p)) ∧
      ∑ i ∈ supporters I p, (b i - max 0 (b i - ρ * I.cost p)) ≤ I.cost p := by
  have hc := (I.cost_pos p).le
  have hterm : ∀ i, b i - max 0 (b i - ρ * I.cost p) = min (b i) (ρ * I.cost p) := by
    intro i
    rcases le_total (b i) (ρ * I.cost p) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]; ring
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  simp_rw [hterm]
  constructor
  · rw [haff]
    apply Finset.sum_le_sum
    intro i _
    apply min_le_min le_rfl
    have : 0 ≤ ρ * I.cost p := mul_nonneg hρ hc
    nlinarith
  · -- `min (b, x) ≤ min (b, α x) / α` for `0 < α ≤ 1`
    have key : ∀ i, min (b i) (ρ * I.cost p) ≤ min (b i) (α * ρ * I.cost p) / α := by
      intro i
      rw [le_div_iff₀ hα0]
      rcases le_total (b i) (α * ρ * I.cost p) with h | h
      · rw [min_eq_left h]
        calc min (b i) (ρ * I.cost p) * α ≤ b i * α :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hα0.le
          _ ≤ b i := by nlinarith [hb i]
      · rw [min_eq_right h]
        calc min (b i) (ρ * I.cost p) * α ≤ ρ * I.cost p * α :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hα0.le
          _ = α * ρ * I.cost p := by ring
    calc ∑ i ∈ supporters I p, min (b i) (ρ * I.cost p)
        ≤ ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p) / α := Finset.sum_le_sum fun i _ => key i
      _ = (∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p)) / α := by rw [Finset.sum_div]
      _ = I.cost p := by rw [← haff]; field_simp
