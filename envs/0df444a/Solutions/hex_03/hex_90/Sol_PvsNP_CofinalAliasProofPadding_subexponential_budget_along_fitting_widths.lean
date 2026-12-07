-- Prove2me | solution 1 for PvsNP.CofinalAliasProofPadding.subexponential_budget_along_fitting_widths
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T09:32:56.232317+00:00
-- url     : https://prove2.me/submissions/ff3774a1-662c-4fe7-a863-95cdb17b7c5d

import Mathlib

set_option autoImplicit false

theorem solution (width rank budget : ℕ → ℕ) (allowed : ℕ → Prop) (ratio : ℕ)
    (pos : 0 < ratio) (increasing : StrictMono width)
    (nextWidth : ∀ j, width (j+1) ≤ (rank j + 1)*ratio)
    (good : ∀ divisor > 0, ∀ lower, ∃ m ≥ lower, allowed m ∧ budget m ≤ 2^(m/divisor))
    (minimum : ℕ) :
    ∃ m j, allowed m ∧ minimum ≤ j ∧ width j ≤ m ∧ m < width (j+1) ∧
      budget m ≤ 2^(rank j) := by
  obtain ⟨m, large, admitted, cost⟩ := good ratio pos (width minimum)
  let existsAbove : ∃ j, m < width j :=
    ⟨m+1, (Nat.lt_succ_self _).trans_le (increasing.id_le _)⟩
  have crossing := Nat.find_spec existsAbove
  have late : minimum < Nat.find existsAbove := by
    by_contra! early
    exact (not_lt_of_ge ((increasing.monotone early).trans large)) crossing
  let j := Nat.find existsAbove-1
  have index : j+1 = Nat.find existsAbove := by omega
  have above : m < width (j+1) := index ▸ crossing
  have fits : width j ≤ m := Nat.le_of_not_gt (Nat.find_min existsAbove (by omega : j < Nat.find existsAbove))
  have scaled : m < (rank j+1)*ratio := above.trans_le (nextWidth j)
  have exponent : m/ratio ≤ rank j := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr scaled)
  exact ⟨m, j, admitted, by omega, fits, above,
    cost.trans (Nat.pow_le_pow_right (by decide) exponent)⟩
