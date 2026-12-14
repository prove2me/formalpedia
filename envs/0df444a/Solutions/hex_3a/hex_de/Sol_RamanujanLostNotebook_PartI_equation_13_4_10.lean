-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:05:47.834959+00:00
-- url     : https://prove2.me/submissions/dbb0445a-1f50-477b-b44c-e01ce9c11b2e

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Definitions.hex_08.hex_30.Def_RNotes_P2M_PartI_equation_13_4_8_aux
import Theorems.hex_49.hex_b7.Thm_RamanujanLostNotebook_PartI_equation_13_4_8

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_10`

Title: Theta shift identity (13.4.10).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.10).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m) 3 q = 3 * (-1 : ℂ)^(m-1) * ((m+1 : ℤ) : ℂ) * q^(-m*m+1) * deriv (ch13Theta 0 0) q +
      (-1 : ℂ)^(m-1) * (m : ℂ) * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) * q^(-m*m) * ch13Theta 0 0 q := by
  classical
  -- The shifted summands, with `x = n + m`.
  let T3 : ℤ → ℂ := fun x => (-1 : ℂ)^x * q^(x*x) * ch13Falling (x-m) 3
  let T2 : ℤ → ℂ := fun x => (-1 : ℂ)^x * q^(x*x) * ch13Falling (x-m) 2
  let T0 : ℤ → ℂ := fun x => (-1 : ℂ)^x * q^(x*x)
  let S : ℂ := (-1 : ℂ)^m * q^(-m*m)
  -- The sign and q-power identities used below.
  have hsign_add : ∀ x : ℤ, (-1 : ℂ)^m * (-1 : ℂ)^(x + -m) = (-1 : ℂ)^x := by
    intro x
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    congr 1
    ring
  have hq_add : ∀ x : ℤ, q^(m*m) * q^(x*x-m*m) = q^(x*x) := by
    intro x
    rw [← zpow_add₀ hq0]
    congr 1
    ring
  -- Summability of the shifted summands.
  have hT3sum : Summable T3 := by
    have h := (theta13_summable_zpow q hq0 hq (2*m) 3).comp_injective
      (Equiv.addRight (-m)).injective
    refine (h.mul_left ((-1 : ℂ)^m * q^(m*m))).congr ?_
    intro x
    dsimp [T3]
    simp only [ch13Falling, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_singleton, Finset.prod_empty, Nat.cast_zero, sub_zero,
      mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [show (x + -m)*(x + -m) + 2*m*(x + -m) = x*x-m*m by ring]
    rw [show ((-1 : ℂ)^m * q^(m*m)) *
        ((-1 : ℂ)^(x + -m) * (↑(x + -m) * ↑(x + -m - 1) * ↑(x + -m - 2)) *
          q^(x*x-m*m))
        = ((-1 : ℂ)^m * (-1 : ℂ)^(x + -m)) *
          (↑(x + -m) * ↑(x + -m - 1) * ↑(x + -m - 2)) *
          (q^(m*m) * q^(x*x-m*m)) by ring]
    rw [hsign_add x, hq_add x]
    ring
  have hT2sum : Summable T2 := by
    have h := (theta13_summable_zpow q hq0 hq (2*m) 2).comp_injective
      (Equiv.addRight (-m)).injective
    refine (h.mul_left ((-1 : ℂ)^m * q^(m*m))).congr ?_
    intro x
    dsimp [T2]
    simp only [ch13Falling, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_singleton, Finset.prod_empty, Nat.cast_zero, sub_zero,
      mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [show (x + -m)*(x + -m) + 2*m*(x + -m) = x*x-m*m by ring]
    rw [show ((-1 : ℂ)^m * q^(m*m)) *
        ((-1 : ℂ)^(x + -m) * (↑(x + -m) * ↑(x + -m - 1)) * q^(x*x-m*m))
        = ((-1 : ℂ)^m * (-1 : ℂ)^(x + -m)) *
          (↑(x + -m) * ↑(x + -m - 1)) *
          (q^(m*m) * q^(x*x-m*m)) by ring]
    rw [hsign_add x, hq_add x]
    ring
  have hT0sum : Summable T0 := by
    have h := theta13_summable_zpow q hq0 hq 0 0
    refine h.congr ?_
    intro x
    dsimp [T0]
    simp only [ch13Falling, Finset.range_zero, Finset.prod_empty, mul_one,
      mul_zero, zero_mul, add_zero]
  -- The shifted series equalities.
  have hT3 : ch13Theta (2*m) 3 q = S * ∑' x : ℤ, T3 x := by
    unfold ch13Theta S T3
    rw [((Equiv.addRight (-m)).tsum_eq _).symm]
    simp only [Equiv.addRight]
    change (∑' x : ℤ, (-1 : ℂ)^(x + -m) * ch13Falling (x + -m) 3 *
      q^((x + -m)*(x + -m) + 2*m*(x + -m))) = S * ∑' x : ℤ, T3 x
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    dsimp [S, T3]
    rw [show (x + -m)*(x + -m) + 2*m*(x + -m) = x*x-m*m by ring]
    rw [show x + -m = x - m by ring]
    have hneg : (-1 : ℂ)^(-m) = (-1 : ℂ)^m := by
      rw [show (-m : ℤ) = -(m) by ring, zpow_neg]
      have h2 : ((-1 : ℂ)^m) * ((-1 : ℂ)^m) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        exact Even.neg_one_zpow ⟨m, rfl⟩
      exact inv_eq_of_mul_eq_one_right h2
    have hs : (-1 : ℂ)^(x - m) = (-1 : ℂ)^x * (-1 : ℂ)^m := by
      rw [show (x - m : ℤ) = x + (-m) by ring]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hneg]
    have hqx : q^(x*x - m*m) = q^(x*x) * q^(-m*m) := by
      rw [show (x*x - m*m : ℤ) = x*x + (-m*m) by ring]
      rw [zpow_add₀ hq0]
    rw [hs, hqx]
    ring
  have hT2 : ch13Theta (2*m) 2 q = S * ∑' x : ℤ, T2 x := by
    unfold ch13Theta S T2
    rw [((Equiv.addRight (-m)).tsum_eq _).symm]
    simp only [Equiv.addRight]
    change (∑' x : ℤ, (-1 : ℂ)^(x + -m) * ch13Falling (x + -m) 2 *
      q^((x + -m)*(x + -m) + 2*m*(x + -m))) = S * ∑' x : ℤ, T2 x
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    dsimp [S, T2]
    rw [show (x + -m)*(x + -m) + 2*m*(x + -m) = x*x-m*m by ring]
    rw [show x + -m = x - m by ring]
    have hneg : (-1 : ℂ)^(-m) = (-1 : ℂ)^m := by
      rw [show (-m : ℤ) = -(m) by ring, zpow_neg]
      have h2 : ((-1 : ℂ)^m) * ((-1 : ℂ)^m) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        exact Even.neg_one_zpow ⟨m, rfl⟩
      exact inv_eq_of_mul_eq_one_right h2
    have hs : (-1 : ℂ)^(x - m) = (-1 : ℂ)^x * (-1 : ℂ)^m := by
      rw [show (x - m : ℤ) = x + (-m) by ring]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hneg]
    have hqx : q^(x*x - m*m) = q^(x*x) * q^(-m*m) := by
      rw [show (x*x - m*m : ℤ) = x*x + (-m*m) by ring]
      rw [zpow_add₀ hq0]
    rw [hs, hqx]
    ring
  have hT0 : ch13Theta 0 0 q = ∑' x : ℤ, T0 x := by
    unfold ch13Theta T0
    simp only [ch13Falling, Finset.range_zero, Finset.prod_empty, mul_one,
      mul_zero, zero_mul, add_zero]
  -- The odd polynomial.
  let D : ℤ → ℂ := fun x => (-1 : ℂ)^x * q^(x*x) *
    ((x : ℂ)^3 - ((3*m*m+3*m+1 : ℤ) : ℂ) * (x : ℂ))
  have hDsum : Summable D := by
    have h3 := theta13_summable_zpow q hq0 hq 0 3
    have h2 := theta13_summable_zpow q hq0 hq 0 2
    have h1 := theta13_summable_zpow q hq0 hq 0 1
    refine ((h3.add (h2.mul_left 3)).add
      (h1.mul_left (1 - ((3*m*m+3*m+1 : ℤ) : ℂ)))).congr ?_
    intro x
    dsimp [D]
    simp only [ch13Falling, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_singleton, Finset.prod_empty, Nat.cast_zero, sub_zero,
      mul_one, one_mul, Nat.cast_one, Nat.cast_ofNat]
    push_cast
    ring
  have hD_anti : ∀ x : ℤ, D (-x) = -D x := by
    intro x
    dsimp [D]
    rw [show (-x)*(-x) = x*x by ring]
    have hs : (-1 : ℂ)^(-x) = (-1 : ℂ)^x := by
      rw [show (-x : ℤ) = x + (-2*x) by ring]
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have h2 : (-1 : ℂ)^(-2*x) = 1 := by
        rw [show (-2*x : ℤ) = -(2*x) by ring, zpow_neg]
        rw [show ((-1 : ℂ)^(2*x)) = 1 by
          rw [← Int.cast_negOnePow]
          simp [Int.negOnePow_two_mul]]
        simp
      rw [h2, mul_one]
    rw [hs]
    push_cast
    ring
  have hDzero : (∑' x : ℤ, D x) = 0 := by
    have h : (∑' x : ℤ, D x) = -(∑' x : ℤ, D x) := by
      calc
        (∑' x : ℤ, D x) = ∑' x : ℤ, D (-x) := ((Equiv.neg ℤ).tsum_eq D).symm
        _ = ∑' x : ℤ, (-D x) := tsum_congr hD_anti
        _ = _ := tsum_neg
    linear_combination h / 2
  have hpoint : ∀ x : ℤ, T3 x + 3 * ((m+1 : ℤ) : ℂ) * T2 x =
      D x + ((m : ℂ) * ((m+1 : ℤ) : ℂ) * ((2*m+1 : ℤ) : ℂ)) * T0 x := by
    intro x
    dsimp [T3, T2, T0, D]
    have hfall : ch13Falling (x-m) 3 + 3 * ((m+1 : ℤ) : ℂ) * ch13Falling (x-m) 2
        = (x : ℂ)^3 - ((3*m*m+3*m+1 : ℤ) : ℂ) * (x : ℂ) +
          ((m*(m+1)*(2*m+1) : ℤ) : ℂ) := by
      unfold ch13Falling
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_singleton,
        Finset.prod_empty, Nat.cast_zero, sub_zero, mul_one, one_mul,
        Nat.cast_one, Nat.cast_ofNat]
      push_cast
      ring
    have hfac : (-1 : ℂ)^x * q^(x*x) * ch13Falling (x-m) 3 +
        3 * ((m+1 : ℤ) : ℂ) * ((-1 : ℂ)^x * q^(x*x) * ch13Falling (x-m) 2)
        = (-1 : ℂ)^x * q^(x*x) * (ch13Falling (x-m) 3 +
          3 * ((m+1 : ℤ) : ℂ) * ch13Falling (x-m) 2) := by ring
    rw [hfac, hfall]
    push_cast
    ring
  -- The key identity.
  have hkey : (∑' x : ℤ, T3 x) + 3 * ((m+1 : ℤ) : ℂ) * (∑' x : ℤ, T2 x) =
      ((m : ℂ) * ((m+1 : ℤ) : ℂ) * ((2*m+1 : ℤ) : ℂ)) * (∑' x : ℤ, T0 x) := by
    calc
      (∑' x : ℤ, T3 x) + 3 * ((m+1 : ℤ) : ℂ) * (∑' x : ℤ, T2 x)
          = (∑' x : ℤ, T3 x) + (∑' x : ℤ, 3 * ((m+1 : ℤ) : ℂ) * T2 x) := by
            rw [tsum_mul_left]
      _ = ∑' x : ℤ, (T3 x + 3 * ((m+1 : ℤ) : ℂ) * T2 x) := by
            rw [Summable.tsum_add hT3sum (hT2sum.mul_left _)]
      _ = ∑' x : ℤ, (D x + ((m : ℂ) * ((m+1 : ℤ) : ℂ) * ((2*m+1 : ℤ) : ℂ)) * T0 x) := by
            apply tsum_congr
            intro x
            exact hpoint x
      _ = (∑' x : ℤ, D x) + (∑' x : ℤ, ((m : ℂ) * ((m+1 : ℤ) : ℂ) * ((2*m+1 : ℤ) : ℂ)) * T0 x) := by
            rw [Summable.tsum_add hDsum (hT0sum.mul_left _)]
      _ = (∑' x : ℤ, D x) + ((m : ℂ) * ((m+1 : ℤ) : ℂ) * ((2*m+1 : ℤ) : ℂ)) * (∑' x : ℤ, T0 x) := by
            rw [tsum_mul_left]
      _ = ((m : ℂ) * ((m+1 : ℤ) : ℂ) * ((2*m+1 : ℤ) : ℂ)) * (∑' x : ℤ, T0 x) := by
            rw [hDzero, zero_add]
  -- The final algebra.
  have h8 := equation_13_4_8 q hq0 hq m
  have hsign : (-1 : ℂ)^(m-1) = -((-1 : ℂ)^m) := by
    rw [show (m-1 : ℤ) = m + (-1 : ℤ) by ring]
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    norm_num
  have hq1 : q^(-m*m+1) = q^(-m*m) * q := by
    rw [show (-m*m+1 : ℤ) = -m*m + 1 by ring, zpow_add₀ hq0, zpow_one]
  have hkey' : ch13Theta (2*m) 3 q =
      S * (((m : ℂ) * ((m+1 : ℤ) : ℂ) * ((2*m+1 : ℤ) : ℂ)) * ch13Theta 0 0 q)
      - 3 * ((m+1 : ℤ) : ℂ) * ch13Theta (2*m) 2 q := by
    rw [hT3, hT2, hT0]
    linear_combination S * hkey
  have hS : S = (-1 : ℂ)^m * q^(-m*m) := rfl
  rw [hkey', h8]
  rw [hS, hsign, hq1]
  push_cast
  ring
