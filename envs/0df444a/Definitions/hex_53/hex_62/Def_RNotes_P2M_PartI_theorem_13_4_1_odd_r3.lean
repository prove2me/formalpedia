-- Prove2me | Definitions.hex_53.hex_62.Def_RNotes_P2M_PartI_theorem_13_4_1_odd_r3
-- name    : RNotes_P2M_PartI_theorem_13_4_1_odd_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:07.440872+00:00
-- url     : https://prove2.me/theorems/536245f1-bfaa-53d7-bc98-6a758087461b
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_4_1_odd
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_4_1_odd` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_4_1_odd of the rnote repository at 4d5ddaa8.

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_4_1_odd`

Title: Analytic regularized odd theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.4.1, p. 291.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology

noncomputable section

-- The regularized exponents are natural numbers by definition.  For the
-- convergence estimate it suffices that they grow at least linearly in
-- the absolute value of the integer index, up to a fixed additive constant.
private lemma c1341_exponent_bound (a n : ℤ) (e : ℕ) :
    n.natAbs ≤ (n * n + a * n + (e : ℤ)).toNat + (a.natAbs + 1) := by
  by_cases hsmall : n.natAbs ≤ a.natAbs + 1
  · omega
  · have ha : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact abs_le.mp (le_rfl : |a| ≤ |a|)
    have hlarge : (a.natAbs : ℤ) + 1 ≤ (n.natAbs : ℤ) := by omega
    have he : 0 ≤ (e : ℤ) := by positivity
    have hquad : (n.natAbs : ℤ) ≤ n * n + a * n + (e : ℤ) := by
      rw [Int.natCast_natAbs n] at hlarge ⊢
      by_cases hn : 0 ≤ n
      · rw [abs_of_nonneg hn] at hlarge ⊢
        have hp : 0 ≤ n * (n + a - 1) :=
          mul_nonneg hn (by omega)
        nlinarith only [hp, he]
      · have hn' : n ≤ 0 := by omega
        rw [abs_of_nonpos hn'] at hlarge ⊢
        have hp : 0 ≤ (-n) * (-n - a - 1) :=
          mul_nonneg (by omega) (by omega)
        nlinarith only [hp, he]
    have hnon : 0 ≤ n * n + a * n + (e : ℤ) := by
      exact (Int.natCast_nonneg _).trans hquad
    have hcast :
        ((n * n + a * n + (e : ℤ)).toNat : ℤ) =
          n * n + a * n + (e : ℤ) := Int.toNat_of_nonneg hnon
    omega

-- The falling factorial is bounded by an elementary polynomial in |n|.
private lemma c1341_falling_bound (n : ℤ) (k : ℕ) :
    ‖ch13Falling n k‖ ≤ ((n.natAbs : ℝ) + (k : ℝ)) ^ k := by
  have hna : ‖(n.natAbs : ℂ)‖ = ‖(n : ℂ)‖ := norm_natAbs n
  have hn : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [← hna, Complex.norm_natCast]
  unfold ch13Falling
  calc
    _ ≤ ∏ i ∈ Finset.range k, ‖((n - (i : ℤ) : ℤ) : ℂ)‖ :=
      Finset.norm_prod_le _ _
    _ ≤ ∏ i ∈ Finset.range k, ((n.natAbs : ℝ) + (k : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i hi
      have hik : (i : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hi).le
      rw [Int.cast_sub, Int.cast_natCast]
      calc
        _ ≤ ‖(n : ℂ)‖ + ‖(i : ℂ)‖ := norm_sub_le _ _
        _ = (n.natAbs : ℝ) + (i : ℝ) := by rw [hn, Complex.norm_natCast]
        _ ≤ _ := by linarith only [hik]
    _ = _ := by simp

-- Shift the standard polynomial-geometric summability theorem by k,
-- then combine its two integer half-lines.
private lemma c1341_major_summable (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (k C : ℕ) :
    Summable (fun n : ℤ =>
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs / r ^ C) := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ k * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one k hrnorm
  have ht : Summable (fun j : ℕ => ((j + k : ℕ) : ℝ) ^ k * r ^ (j + k)) :=
    (summable_nat_add_iff k).2 hs
  have hp : Summable (fun j : ℕ => ((j : ℝ) + (k : ℝ)) ^ k * r ^ j) := by
    refine (ht.div_const (r ^ k)).congr ?_
    intro j
    change ((j + k : ℕ) : ℝ) ^ k * r ^ (j + k) / r ^ k =
      ((j : ℝ) + (k : ℝ)) ^ k * r ^ j
    rw [Nat.cast_add, pow_add, ← mul_assoc]
    exact mul_div_cancel_right₀ _ (pow_ne_zero k hr.ne')
  have hz : Summable (fun n : ℤ =>
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hp
    · simpa using hp
  exact hz.div_const (r ^ C)

-- A bound uniform over the whole disk of radius r (including its center).
private lemma c1341_term_bound (a n : ℤ) (k e : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖(-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + a * n + (e : ℤ)).toNat‖ ≤
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs / r ^ (a.natAbs + 1) := by
  let E : ℕ := (n * n + a * n + (e : ℤ)).toNat
  let C : ℕ := a.natAbs + 1
  let A : ℝ := ((n.natAbs : ℝ) + (k : ℝ)) ^ k
  have hE : n.natAbs ≤ E + C := c1341_exponent_bound a n e
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpow : r ^ E ≤ r ^ n.natAbs / r ^ C := by
    apply (le_div_iff₀ (pow_pos hr C)).2
    rw [← pow_add]
    exact pow_le_pow_of_le_one hr.le hr1.le hE
  have hsign : ‖(-1 : ℂ) ^ n‖ = 1 := by
    simp [norm_zpow]
  change ‖(-1 : ℂ) ^ n * ch13Falling n k * q ^ E‖ ≤ A * r ^ n.natAbs / r ^ C
  rw [norm_mul, norm_mul, hsign, one_mul, norm_pow]
  calc
    _ ≤ A * r ^ E :=
      mul_le_mul (c1341_falling_bound n k)
        (pow_le_pow_left₀ (norm_nonneg q) hq E)
        (pow_nonneg (norm_nonneg q) _) hA
    _ ≤ A * (r ^ n.natAbs / r ^ C) :=
      mul_le_mul_of_nonneg_left hpow hA
    _ = _ := by ring

-- Uniformly summable holomorphic monomials on every smaller open disk.
private lemma c1341_differentiableOn (a : ℤ) (k e : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) :
    DifferentiableOn ℂ (ch13ThetaScaled a k e) (Metric.ball 0 r) := by
  unfold ch13ThetaScaled
  apply Complex.differentiableOn_tsum_of_summable_norm
    (c1341_major_summable r hr hr1 k (a.natAbs + 1))
  · intro n
    have hd : Differentiable ℂ (fun q : ℂ =>
        (-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + a * n + (e : ℤ)).toNat) := by
      fun_prop
    exact hd.differentiableOn
  · exact Metric.isOpen_ball
  · intro n q hq
    have hn : ‖q‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hq
    exact c1341_term_bound a n k e r hr hr1 q hn.le

lemma c1341_analyticOnNhd (a : ℤ) (k e : ℕ) :
    AnalyticOnNhd ℂ (ch13ThetaScaled a k e) (Metric.ball 0 1) := by
  intro q hq
  have hq' : ‖q‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  obtain ⟨r, hqr, hr1⟩ := exists_between hq'
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hmem : q ∈ Metric.ball (0 : ℂ) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hqr
  exact (c1341_differentiableOn a k e r hr hr1).analyticAt
    (Metric.isOpen_ball.mem_nhds hmem)

end

theorem theorem_13_4_1_odd (m : ℤ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ => ch13ThetaScaled (2 * m + 1) k (m * m + m).toNat q) (Metric.ball 0 1) := by
  exact c1341_analyticOnNhd (2 * m + 1) k (m * m + m).toNat
end RamanujanLostNotebook.PartI


