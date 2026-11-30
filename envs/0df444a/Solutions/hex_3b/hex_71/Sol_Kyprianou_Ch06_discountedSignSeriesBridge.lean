-- Prove2me | solution 1 for Kyprianou.Ch06.discountedSignSeriesBridge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:45:05.919756+00:00
-- url     : https://prove2.me/submissions/04016ff6-e118-4828-bcd6-9bac0adfab09

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Convert the finite real discounted probability series to the lower-integral
mesh series, with the exponential probability comparison in both directions. -/
theorem solution (a : Nat → ENNReal) (ha : ∀ n, a n≤1) (h : Real) (hh : 0<h) :
    let F := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*
      (ENNReal.ofReal (Real.exp (-((n+1:Real)*h)))*a n)
    let b := ∑' n : Nat, (Real.exp (-h))^(n+1)/(n+1:Real)*(a n).toReal
    F=ENNReal.ofReal b ∧ F<⊤ ∧
      (∀ C : Real, Real.exp (-b)≥Real.exp (-C) → F≤ENNReal.ofReal C) ∧
      (∀ M : ENNReal, M<⊤ → Real.exp (-b)≤Real.exp (-M.toReal) → M≤F) := by
  dsimp only
  let q := Real.exp (-h)
  have hq : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  let f (n : Nat) : Real := q^(n+1)/(n+1:Real)*(a n).toReal
  have hn (n : Nat) : 0≤f n := mul_nonneg (div_nonneg (pow_nonneg hq.le _) (by positivity)) ENNReal.toReal_nonneg
  have hs : Summable f := by
    apply Summable.of_nonneg_of_le hn _ (summable_geometric_of_lt_one hq.le hq1)
    intro n
    have ha' : (a n).toReal≤1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (ha n)
    dsimp [f]
    calc
      _ ≤ q^(n+1)/(n+1:Real)*1 := mul_le_mul_of_nonneg_left ha' (div_nonneg (pow_nonneg hq.le _) (by positivity))
      _ ≤ q^(n+1) := by rw [mul_one]; exact div_le_self (pow_nonneg hq.le _) (by linarith [Nat.cast_nonneg (α := Real) n])
      _ ≤ q^n := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq.le _) hq1.le
  have he (n : Nat) : ENNReal.ofReal (1/(n+1:Real))*
      (ENNReal.ofReal (Real.exp (-((n+1:Real)*h)))*a n) = ENNReal.ofReal (f n) := by
    rw [show Real.exp (-((n+1:Real)*h))=q^(n+1) by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (ha n)),← ENNReal.ofReal_mul (pow_nonneg hq.le _),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
  refine ⟨rfl,ENNReal.ofReal_lt_top,?_,?_⟩
  · intro C hC
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_le_exp.mp hC])
  · intro M hM hC
    rw [← ENNReal.ofReal_toReal hM.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_le_exp.mp hC])
