-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:05:53.989796+00:00
-- url     : https://prove2.me/submissions/3f215e30-c8b5-4918-a333-a02293654213

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Definitions.hex_b8.hex_e5.Def_RNotes_P2M_PartI_equation_13_4_11_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_11`

Title: Theta shift identity (13.4.11).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.11).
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
    ch13Theta (2*m+1) 3 q = (-1 : ℂ)^m * q^(1-m-m*m) * deriv (ch13Theta 1 1) q +
      3 * (-1 : ℂ)^m * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) * q^(-m*m-m) * ch13Theta 1 1 q := by
  classical
  -- The derivative of `ch13Theta 1 1`.
  let D : ℂ := ∑' n : ℤ, (-1 : ℂ)^n * (n : ℂ) * ((n : ℂ)^2 + (n : ℂ)) * q ^ (n * n + 1 * n - 1)
  have hTderiv : HasDerivAt (fun z : ℂ => ch13Theta 1 1 z) D q := theta13_one_hasDeriv q hq0 hq
  have hD : deriv (ch13Theta 1 1) q = D := hTderiv.deriv
  -- The base series `f n = (-1)^n q^(n^2+n)`.
  let f : ℤ → ℂ := fun n => (-1 : ℂ)^n * q^(n*n+1*n)
  -- Summability of the polynomial multiples.
  have hf0 : Summable f := by
    have h := theta13_summable_zpow q hq0 hq 1 0
    refine h.congr ?_
    intro n
    simp [f, ch13Falling, Finset.range_zero]
  have hf1 : Summable (fun n : ℤ => (n : ℂ) * f n) := by
    have h := theta13_summable_zpow q hq0 hq 1 1
    refine h.congr ?_
    intro n
    simp [f, ch13Falling, Finset.prod_range_succ, Finset.range_one]
    ring
  have hf2' : Summable (fun n : ℤ => ((n : ℂ) * ((n - 1 : ℤ) : ℂ)) * f n) := by
    have h := theta13_summable_zpow q hq0 hq 1 2
    refine h.congr ?_
    intro n
    simp [f, ch13Falling, Finset.prod_range_succ, Finset.range_one]
    ring
  have hf2 : Summable (fun n : ℤ => (n : ℂ)^2 * f n) := by
    refine (hf2'.add hf1).congr ?_
    intro n
    push_cast
    ring
  have hf3' : Summable (fun n : ℤ => ((n : ℂ) * ((n - 1 : ℤ) : ℂ) * ((n - 2 : ℤ) : ℂ)) * f n) := by
    have h := theta13_summable_zpow q hq0 hq 1 3
    refine h.congr ?_
    intro n
    simp [f, ch13Falling, Finset.prod_range_succ, Finset.range_one]
    ring
  have hf3 : Summable (fun n : ℤ => (n : ℂ)^3 * f n) := by
    refine ((hf3'.add (hf2'.mul_left 3)).add hf1).congr ?_
    intro n
    push_cast
    ring
  -- The involution `e n = -n-1`.
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))
  have he (n : ℤ) : e n = -n + -1 := rfl
  have hfe (n : ℤ) : f (e n) = -f n := by
    rw [he]
    dsimp [f]
    rw [show (-n + -1)*(-n + -1)+1*(-n + -1) = n*n+1*n by ring]
    have hs : (-1 : ℂ)^(-n + -1) = -((-1 : ℂ)^n) := by
      rw [← Int.cast_negOnePow, ← Int.cast_negOnePow]
      have h : (-n + -1).negOnePow = -(n.negOnePow) := by
        rw [show (-n + -1 : ℤ) = -(n+1) by ring, Int.negOnePow_neg, Int.negOnePow_succ]
      rw [h]
      norm_num
    rw [hs]
    ring
  -- `T_0 = 0`.
  have hT0 : (∑' n : ℤ, f n) = 0 := by
    have h : (∑' n : ℤ, f n) = -(∑' n : ℤ, f n) := by
      calc
        (∑' n : ℤ, f n) = ∑' n : ℤ, f (e n) := (e.tsum_eq f).symm
        _ = ∑' n : ℤ, (-f n) := tsum_congr hfe
        _ = _ := tsum_neg
    linear_combination h / 2
  -- `T_2 = -T_1`.
  have hT2 : (∑' n : ℤ, (n : ℂ)^2 * f n) = -(∑' n : ℤ, (n : ℂ) * f n) := by
    let g2 : ℤ → ℂ := fun n => (n : ℂ)^2 * f n
    let g1 : ℤ → ℂ := fun n => (n : ℂ) * f n
    let g0 : ℤ → ℂ := fun n => f n
    have h2e : Summable (fun n => g2 (e n)) := hf2.comp_injective e.injective
    have hpoint : ∀ n : ℤ, g2 (e n) = -(g2 n + 2*g1 n + g0 n) := by
      intro n
      dsimp [g2, g1, g0]
      rw [hfe, he]
      push_cast
      ring
    have hsum : (∑' n : ℤ, g2 (e n)) =
        -((∑' n : ℤ, g2 n) + 2 * (∑' n : ℤ, g1 n) + (∑' n : ℤ, g0 n)) := by
      rw [show (∑' n : ℤ, g2 (e n)) = ∑' n : ℤ, -(g2 n + 2*g1 n + g0 n) from tsum_congr hpoint]
      rw [tsum_neg]
      rw [Summable.tsum_add (hf2.add (hf1.mul_left 2)) hf0]
      rw [Summable.tsum_add hf2 (hf1.mul_left 2)]
      rw [tsum_mul_left]
    have hleft : (∑' n : ℤ, g2 (e n)) = ∑' n : ℤ, g2 n := e.tsum_eq g2
    rw [hleft] at hsum
    dsimp [g2, g1, g0] at hsum ⊢
    rw [hT0] at hsum
    linear_combination hsum / 2
  -- The left-hand side, expanded.
  have hLHS : ch13Theta (2*m+1) 3 q = (-1 : ℂ)^m * q^(-m*m-m) *
      ((∑' n : ℤ, (n : ℂ)^3 * f n) - ((3*m+3 : ℤ) : ℂ) * (∑' n : ℤ, (n : ℂ)^2 * f n)
        + ((3*m*m+6*m+2 : ℤ) : ℂ) * (∑' n : ℤ, (n : ℂ) * f n)
        - ((m*m*m+3*m*m+2*m : ℤ) : ℂ) * (∑' n : ℤ, f n)) := by
    have hsign : ∀ n : ℤ, (-1 : ℂ)^(n-m) = (-1 : ℂ)^m * (-1 : ℂ)^n := by
      intro n
      rw [show n - m = m + n + (-2*m) by ring,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      have h2 : (-1 : ℂ)^(-2*m) = 1 := by
        rw [show (-2*m : ℤ) = -(2*m) by ring, zpow_neg]
        rw [show ((-1 : ℂ)^(2*m)) = 1 by
          rw [← Int.cast_negOnePow]
          simp [Int.negOnePow_two_mul]]
        simp
      rw [h2, mul_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hpoint : ∀ n : ℤ, (-1 : ℂ)^(n-m) *
        (((n-m : ℤ) : ℂ) * ((n-m-1 : ℤ) : ℂ) * ((n-m-2 : ℤ) : ℂ)) *
        q^((n-m)*(n-m)+(2*m+1)*(n-m))
        = (-1 : ℂ)^m * q^(-m*m-m) *
          (((n : ℂ)^3 * f n) - ((3*m+3 : ℤ) : ℂ) * ((n : ℂ)^2 * f n)
            + ((3*m*m+6*m+2 : ℤ) : ℂ) * ((n : ℂ) * f n)
            - ((m*m*m+3*m*m+2*m : ℤ) : ℂ) * f n) := by
      intro n
      dsimp [f]
      rw [show (n-m)*(n-m)+(2*m+1)*(n-m) = -m*m-m+(n*n+1*n) by ring]
      rw [hsign n, zpow_add₀ hq0]
      push_cast
      ring
    calc
      ch13Theta (2*m+1) 3 q
          = ∑' n : ℤ, (-1 : ℂ)^(n-m) *
              (((n-m : ℤ) : ℂ) * ((n-m-1 : ℤ) : ℂ) * ((n-m-2 : ℤ) : ℂ)) *
              q^((n-m)*(n-m)+(2*m+1)*(n-m)) := by
            unfold ch13Theta
            simp only [ch13Falling, Finset.prod_range_succ, Finset.range_one,
              Finset.prod_singleton, Nat.cast_zero, sub_zero, mul_one]
            exact ((Equiv.addRight (-m)).tsum_eq _).symm
      _ = ∑' n : ℤ, (-1 : ℂ)^m * q^(-m*m-m) *
          (((n : ℂ)^3 * f n) - ((3*m+3 : ℤ) : ℂ) * ((n : ℂ)^2 * f n)
            + ((3*m*m+6*m+2 : ℤ) : ℂ) * ((n : ℂ) * f n)
            - ((m*m*m+3*m*m+2*m : ℤ) : ℂ) * f n) := tsum_congr hpoint
      _ = (-1 : ℂ)^m * q^(-m*m-m) *
          ((∑' n : ℤ, (n : ℂ)^3 * f n) - ((3*m+3 : ℤ) : ℂ) * (∑' n : ℤ, (n : ℂ)^2 * f n)
            + ((3*m*m+6*m+2 : ℤ) : ℂ) * (∑' n : ℤ, (n : ℂ) * f n)
            - ((m*m*m+3*m*m+2*m : ℤ) : ℂ) * (∑' n : ℤ, f n)) := by
            rw [tsum_mul_left]
            congr 1
            rw [Summable.tsum_sub ((hf3.sub (hf2.mul_left _)).add (hf1.mul_left _)) (hf0.mul_left _)]
            rw [Summable.tsum_add (hf3.sub (hf2.mul_left _)) (hf1.mul_left _)]
            rw [Summable.tsum_sub hf3 (hf2.mul_left _)]
            rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
  -- The right-hand side, expanded.
  have hRHS : (-1 : ℂ)^m * q^(1-m-m*m) * deriv (ch13Theta 1 1) q +
      3 * (-1 : ℂ)^m * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) * q^(-m*m-m) * ch13Theta 1 1 q
      = (-1 : ℂ)^m * q^(-m*m-m) *
      ((∑' n : ℤ, (n : ℂ)^3 * f n) + (∑' n : ℤ, (n : ℂ)^2 * f n)
        + ((3*(m+1)*(m+2) : ℤ) : ℂ) * (∑' n : ℤ, (n : ℂ) * f n)) := by
    rw [hD]
    have hT1 : ch13Theta 1 1 q = ∑' n : ℤ, (n : ℂ) * f n := by
      unfold ch13Theta
      simp only [ch13Falling, Finset.prod_range_succ, Finset.range_one,
        Finset.prod_singleton, Nat.cast_zero, sub_zero, mul_one]
      apply tsum_congr
      intro n
      dsimp [f]
      ring
    rw [hT1]
    have hDexp : q^(1-m-m*m) * D =
        ∑' n : ℤ, q^(-m*m-m) * ((n : ℂ)^3 + (n : ℂ)^2) * f n := by
      dsimp [D]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [f]
      have hq : q^(1-m-m*m) * q^(n*n+1*n-1) = q^(-m*m-m) * q^(n*n+1*n) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        ring
      calc
        q^(1-m-m*m) * ((-1)^n * ↑n * (↑n^2 + ↑n) * q^(n*n+1*n-1))
            = ((-1)^n * ↑n * (↑n^2 + ↑n)) * (q^(1-m-m*m) * q^(n*n+1*n-1)) := by ring
        _ = ((-1)^n * ↑n * (↑n^2 + ↑n)) * (q^(-m*m-m) * q^(n*n+1*n)) := by rw [hq]
        _ = q^(-m*m-m) * (↑n^3 + ↑n^2) * ((-1)^n * q^(n*n+1*n)) := by ring
    have hfirst : (-1 : ℂ)^m * q^(1-m-m*m) * D =
        ∑' n : ℤ, (-1 : ℂ)^m * q^(-m*m-m) * ((n : ℂ)^3 + (n : ℂ)^2) * f n := by
      rw [show (-1 : ℂ)^m * q^(1-m-m*m) * D = (-1 : ℂ)^m * (q^(1-m-m*m) * D) by ring]
      rw [hDexp, ← tsum_mul_left]
      apply tsum_congr
      intro n
      ring
    have hsecond : 3 * (-1 : ℂ)^m * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) * q^(-m*m-m) *
        (∑' n : ℤ, (n : ℂ) * f n)
        = ∑' n : ℤ, 3 * (-1 : ℂ)^m * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) *
            q^(-m*m-m) * ((n : ℂ) * f n) := by
      rw [tsum_mul_left]
    rw [hfirst, hsecond]
    have hsum1 : Summable (fun n : ℤ => (-1 : ℂ)^m * q^(-m*m-m) * ((n : ℂ)^3 + (n : ℂ)^2) * f n) := by
      refine Summable.congr ((hf3.add hf2).mul_left ((-1 : ℂ)^m * q^(-m*m-m))) ?_
      intro n
      ring
    have hsum2 : Summable (fun n : ℤ => 3 * (-1 : ℂ)^m * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) *
        q^(-m*m-m) * ((n : ℂ) * f n)) :=
      hf1.mul_left _
    rw [← Summable.tsum_add hsum1 hsum2]
    have hAB : (∑' n : ℤ, (n : ℂ)^3 * f n) + (∑' n : ℤ, (n : ℂ)^2 * f n)
          + ((3*(m+1)*(m+2) : ℤ) : ℂ) * (∑' n : ℤ, (n : ℂ) * f n)
        = ∑' n : ℤ, ((n : ℂ)^3 + (n : ℂ)^2 + ((3*(m+1)*(m+2) : ℤ) : ℂ) * (n : ℂ)) * f n := by
      rw [← tsum_mul_left]
      rw [← Summable.tsum_add hf3 hf2]
      rw [← Summable.tsum_add (hf3.add hf2) (hf1.mul_left _)]
      apply tsum_congr
      intro n
      ring
    have hRHSsum : (-1 : ℂ)^m * q^(-m*m-m) *
        ((∑' n : ℤ, (n : ℂ)^3 * f n) + (∑' n : ℤ, (n : ℂ)^2 * f n)
          + ((3*(m+1)*(m+2) : ℤ) : ℂ) * (∑' n : ℤ, (n : ℂ) * f n))
        = ∑' n : ℤ, (-1 : ℂ)^m * q^(-m*m-m) *
            ((n : ℂ)^3 + (n : ℂ)^2 + ((3*(m+1)*(m+2) : ℤ) : ℂ) * (n : ℂ)) * f n := by
      rw [hAB, ← tsum_mul_left]
      apply tsum_congr
      intro n
      ring
    rw [hRHSsum]
    apply tsum_congr
    intro n
    push_cast
    ring
  rw [hLHS, hRHS, hT0, hT2]
  push_cast
  ring
