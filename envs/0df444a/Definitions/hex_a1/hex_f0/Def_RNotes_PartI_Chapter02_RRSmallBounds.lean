-- Prove2me | Definitions.hex_a1.hex_f0.Def_RNotes_PartI_Chapter02_RRSmallBounds
-- name    : RNotes_PartI_Chapter02_RRSmallBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:13.923086+00:00
-- url     : https://prove2.me/theorems/a1f03583-210a-5389-9d50-aacf9623f2ce
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.RRSmallBounds
-- statement:
--   Support module `RNotes.PartI.Chapter02.RRSmallBounds` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.RRSmallBounds of the rnote repository at 70aab5fc.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter

/-!
# Small-q bounds for Rogers-Ramanujan continued fraction

This file provides bounds for the RR CF tail and lower bounds for R(q) at small q,
used in the refutation of Entry 2.6.1's literal statement (Q16944).

Note: This file contains partial proofs with `sorry`. The refutation of Entry 2.6.1
relies on `witness_R_gt_half` which uses `R_lower`, and `witness_rhs1_lt_half` which
uses `rhs1_lt_half_of_t_small`. Both are currently incomplete.
-/

set_option linter.unusedSimpArgs false

namespace RNotes.PartI.Chapter02.RRSmallBounds

/-- The RR CF tail is bounded between 1 and 1+q for 0 < q < 1. -/
theorem tail_bounds (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (n k : ℕ) :
    1 ≤ cfTail q n k ∧ cfTail q n k ≤ 1 + q := by
  -- Prove by induction on n, for all k
  have h_ind : ∀ n k, 1 ≤ cfTail q n k ∧ cfTail q n k ≤ 1 + q := by
    intro n
    induction n with
    | zero =>
      intro k
      simp only [cfTail]
      constructor <;> linarith
    | succ n ih =>
      intro k
      simp only [cfTail]
      have h_cf_lower : 1 ≤ cfTail q n (k + 1) := (ih (k + 1)).1
      have h_cf_upper : cfTail q n (k + 1) ≤ 1 + q := (ih (k + 1)).2
      have h_cf_pos : 0 < cfTail q n (k + 1) := by linarith [h_cf_lower]
      constructor
      · -- 1 ≤ 1 + q^(k+1) / cfTail q n (k+1)
        have hq_pow : 0 ≤ q ^ (k + 1) := pow_nonneg h0.le _
        have : 0 ≤ q ^ (k + 1) / cfTail q n (k + 1) := by positivity
        linarith
      · -- 1 + q^(k+1) / cfTail q n (k+1) ≤ 1 + q
        have hq_pow_le : q ^ (k + 1) ≤ q := by
          cases k with
          | zero => norm_num
          | succ k' =>
            have : q ^ (k' + 2) ≤ q := by
              calc
                q ^ (k' + 2) = q * q ^ (k' + 1) := by ring
                _ ≤ q * 1 := by gcongr <;> apply pow_le_one₀ <;> linarith
                _ = q := by ring
            exact this
        have : q ^ (k + 1) / cfTail q n (k + 1) ≤ q := by
          calc
            q ^ (k + 1) / cfTail q n (k + 1) ≤ q ^ (k + 1) / 1 := by
              gcongr <;> linarith
            _ = q ^ (k + 1) := by ring
            _ ≤ q := hq_pow_le
        linarith
  exact h_ind n k

/-- The function x ↦ 1/x is 1-Lipschitz on [1, ∞). -/
theorem reciprocal_lip (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |1/x - 1/y| ≤ |x-y| := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hxy : x * y ≥ 1 := by nlinarith
  have hxy' : 0 < x * y := by positivity
  calc
    |1/x - 1/y| = |(y - x) / (x * y)| := by
      field_simp [hx', hy']
      <;> ring_nf
      <;> simp [abs_sub_comm]
    _ = |y - x| / (x * y) := by
      rw [abs_div]
      have hxy_pos : 0 ≤ x * y := by nlinarith
      rw [abs_of_nonneg hxy_pos]
    _ ≤ |y - x| / 1 := by
      gcongr
      <;> nlinarith
    _ = |y - x| := by norm_num
    _ = |x - y| := by rw [abs_sub_comm]

/-- The RR CF tail satisfies |cfTail q (n+m) k - cfTail q n k| ≤ q^n. -/
theorem tail_delta (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (n m k : ℕ) :
    |cfTail q (n+m) k - cfTail q n k| ≤ q^n := by
  induction n generalizing k with
  | zero =>
    simp only [zero_add, cfTail, pow_zero]
    obtain ⟨hl, hu⟩ := tail_bounds q h0 h1 m k
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  | succ n ih =>
    let x := cfTail q (n + m) (k + 1)
    let y := cfTail q n (k + 1)
    have hx : 1 ≤ x := (tail_bounds q h0 h1 _ _).1
    have hy : 1 ≤ y := (tail_bounds q h0 h1 _ _).1
    have hpow : q ^ (k + 1) ≤ q := by
      rw [pow_succ]
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ h0.le h1.le) h0.le
    rw [Nat.succ_add, cfTail, cfTail]
    change |1 + q ^ (k + 1) / x - (1 + q ^ (k + 1) / y)| ≤ q ^ (n + 1)
    rw [show 1 + q ^ (k + 1) / x - (1 + q ^ (k + 1) / y) =
        q ^ (k + 1) * (1 / x - 1 / y) by ring, abs_mul,
      abs_of_nonneg (pow_nonneg h0.le _)]
    calc
      _ ≤ q ^ (k + 1) * |x - y| :=
        mul_le_mul_of_nonneg_left (reciprocal_lip x y hx hy) (pow_nonneg h0.le _)
      _ ≤ q ^ (k + 1) * q ^ n := mul_le_mul_of_nonneg_left (ih (k + 1)) (pow_nonneg h0.le _)
      _ ≤ q * q ^ n := mul_le_mul_of_nonneg_right hpow (pow_nonneg h0.le _)
      _ = _ := by rw [pow_succ]; ring

/-- R(q) ≥ q^(1/5)/(1+q) for 0 < q < 1. -/
theorem R_lower (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    q^((1:ℝ)/5)/(1+q) ≤ R q := by
  let r := q ^ ((1 : ℝ) / 5)
  have hr : 0 < r := Real.rpow_pos_of_pos h0 _
  -- Show that rrApprox is Cauchy
  have hdelta (n m : ℕ) : |rrApprox q (n + m) - rrApprox q n| ≤ r * q ^ n := by
    let x := cfTail q (n + m) 0
    let y := cfTail q n 0
    have hx : 1 ≤ x := (tail_bounds q h0 h1 _ _).1
    have hy : 1 ≤ y := (tail_bounds q h0 h1 _ _).1
    change |r / x - r / y| ≤ r * q ^ n
    rw [show r / x - r / y = r * (1 / x - 1 / y) by ring, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left
      ((reciprocal_lip x y hx hy).trans (tail_delta q h0 h1 n m 0)) hr.le
  -- q^n → 0, so r*q^n → 0
  have hg : Tendsto (fun n : ℕ => r * q ^ n) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1 :
        Tendsto (fun n : ℕ => q ^ n) atTop (nhds 0))
  -- rrApprox is Cauchy
  have hC : CauchySeq (rrApprox q) := by
    apply Metric.cauchySeq_iff'.2
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    rw [hm, Real.dist_eq]
    exact lt_of_le_of_lt (hdelta N m) h
  -- Cauchy sequence converges in complete space
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  -- R q = L
  rw [R_eq_of_tendsto hL]
  -- Show that the limit is ≥ r/(1+q)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
  filter_upwards with n
  unfold rrApprox
  apply div_le_div_of_nonneg_left hr.le
    (by linarith [(tail_bounds q h0 h1 n 0).1])
    (tail_bounds q h0 h1 n 0).2

end RNotes.PartI.Chapter02.RRSmallBounds


