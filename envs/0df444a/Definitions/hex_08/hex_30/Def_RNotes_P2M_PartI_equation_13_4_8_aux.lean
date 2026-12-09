-- Prove2me | Definitions.hex_08.hex_30.Def_RNotes_P2M_PartI_equation_13_4_8_aux
-- name    : RNotes_P2M_PartI_equation_13_4_8_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:39:29.208693+00:00
-- url     : https://prove2.me/theorems/0830619a-7f3f-548b-95f5-68ac045da10b
-- title:
--   Lost Notebook formalization support module P2M.PartI.equation_13_4_8_aux
-- statement:
--   Support module `RNotes.P2M.PartI.equation_13_4_8_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.equation_13_4_8_aux of the rnote repository at a2ae6367.

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary estimates for the theta shift identities of Chapter 13

These lemmas provide the summability of the bilateral theta series with
integer exponents and the termwise derivative of the square theta, used in
`equation_13_4_8.lean` and the neighbouring shift identities.
-/
open scoped BigOperators Topology
namespace RamanujanLostNotebook.PartI

noncomputable section

/-- The regularized exponent is at least `|n|`, up to a fixed additive
constant depending on the linear coefficient. -/
private lemma theta13_exponent_bound (a n : ℤ) (e : ℕ) :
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

/-- The falling factorial is bounded by an elementary polynomial in `|n|`. -/
private lemma theta13_falling_bound (n : ℤ) (k : ℕ) :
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

/-- A summable polynomial-geometric majorant, uniform on both half-lines. -/
private lemma theta13_major_summable (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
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

/-- Uniform term estimate on the disk of radius `r`. -/
private lemma theta13_term_bound (a n : ℤ) (k e : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖(-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + a * n + (e : ℤ)).toNat‖ ≤
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs / r ^ (a.natAbs + 1) := by
  let E : ℕ := (n * n + a * n + (e : ℤ)).toNat
  let C : ℕ := a.natAbs + 1
  let A : ℝ := ((n.natAbs : ℝ) + (k : ℝ)) ^ k
  have hE : n.natAbs ≤ E + C := theta13_exponent_bound a n e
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
      mul_le_mul (theta13_falling_bound n k)
        (pow_le_pow_left₀ (norm_nonneg q) hq E)
        (pow_nonneg (norm_nonneg q) _) hA
    _ ≤ A * (r ^ n.natAbs / r ^ C) :=
      mul_le_mul_of_nonneg_left hpow hA
    _ = _ := by ring

/-- Absolute summability of the regularized (nonnegative-exponent) theta series. -/
lemma theta13_summable_scaled (q : ℂ) (hq : ‖q‖ < 1) (a : ℤ) (k e : ℕ) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * ch13Falling n k *
      q ^ (n * n + a * n + (e : ℤ)).toNat) := by
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  exact (theta13_major_summable r hr hr1 k (a.natAbs + 1)).of_norm_bounded
    (fun n => theta13_term_bound a n k e r hr hr1 q hqr.le)

/-- The shift `e = (|a|+1)^2` makes every exponent nonnegative. -/
private lemma theta13_shift_nonneg (a n : ℤ) :
    0 ≤ n * n + a * n + (((a.natAbs + 1) ^ 2 : ℕ) : ℤ) := by
  have ha : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact abs_le.mp (le_rfl : |a| ≤ |a|)
  have he : (a : ℤ) ^ 2 ≤ (((a.natAbs + 1) ^ 2 : ℕ) : ℤ) := by
    have h1 : (a : ℤ) ^ 2 ≤ ((a.natAbs : ℤ) ^ 2) := by
      simpa [sq_le_sq, Int.natCast_natAbs]
    have h2 : ((a.natAbs : ℤ) ^ 2) ≤ (((a.natAbs + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast
      nlinarith [abs_nonneg a]
    exact h1.trans h2
  nlinarith [sq_nonneg (2 * n + a)]

/-- Absolute summability of the bilateral theta series with integer exponents. -/
lemma theta13_summable_zpow (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (a : ℤ) (k : ℕ) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + a * n)) := by
  let e : ℕ := (a.natAbs + 1) ^ 2
  have he : ∀ n : ℤ, 0 ≤ n * n + a * n + (e : ℤ) := by
    intro n
    exact theta13_shift_nonneg a n
  have h := theta13_summable_scaled q hq a k e
  refine (h.mul_left (q ^ (-(e : ℤ)))).congr ?_
  intro n
  rw [show q ^ (-(e : ℤ)) *
        ((-1 : ℂ) ^ n * ch13Falling n k *
          q ^ (n * n + a * n + (e : ℤ)).toNat) =
      ((-1 : ℂ) ^ n * ch13Falling n k) *
        (q ^ (-(e : ℤ)) * q ^ (n * n + a * n + (e : ℤ)).toNat) by ring]
  rw [← zpow_natCast, ← zpow_add₀ hq0]
  congr 1
  rw [Int.toNat_of_nonneg (he n)]
  ring

/-- Absolute summability of quadratic polynomial multiples of the square theta. -/
lemma theta13_poly_summable (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (A B C : ℂ) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n *
      (A * (n : ℂ) ^ 2 + B * (n : ℂ) + C) * q ^ (n * n)) := by
  have h2 := theta13_summable_zpow q hq0 hq 0 2
  have h1 := theta13_summable_zpow q hq0 hq 0 1
  have h0 := theta13_summable_zpow q hq0 hq 0 0
  have hsign : Summable (fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n * n)) := by
    simpa [ch13Falling, Finset.range_zero] using h0
  have hn : Summable (fun n : ℤ => (-1 : ℂ) ^ n * (n : ℂ) * q ^ (n * n)) := by
    simpa [ch13Falling, Finset.prod_range_succ, Finset.range_one] using h1
  have hn2 : Summable (fun n : ℤ => (-1 : ℂ) ^ n * (n : ℂ) ^ 2 * q ^ (n * n)) := by
    have h2' : Summable (fun n : ℤ => (-1 : ℂ) ^ n *
        ((n : ℂ) * ((n - 1 : ℤ) : ℂ)) * q ^ (n * n)) := by
      simpa [ch13Falling, Finset.prod_range_succ, Finset.range_one] using h2
    refine (h2'.add hn).congr ?_
    intro n
    push_cast
    ring
  have hA := hn2.mul_left A
  have hB := hn.mul_left B
  have hC := hsign.mul_left C
  refine (hA.add hB).add hC |>.congr ?_
  intro n
  ring_nf

/-- The derivative term estimate on a disk of radius `r < 1`. -/
private lemma theta13_deriv_bound (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℤ) :
    ‖(-1 : ℂ) ^ n * (n : ℂ) ^ 2 * z ^ (n * n - 1)‖ ≤
      (1 / r) * (n.natAbs : ℝ) ^ 2 * r ^ n.natAbs := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hNpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have hcastN : ((n.natAbs : ℤ) ^ 2) = n * n := by
    rw [Int.natCast_natAbs]
    rcases le_or_gt 0 n with hn0 | hneg
    · rw [abs_of_nonneg hn0]; ring
    · rw [abs_of_neg hneg]; ring
  have hbase : 0 ≤ (n.natAbs : ℝ) ^ 2 * r ^ n.natAbs := by positivity
  have hle : (1 : ℝ) ≤ 1 / r := by
    rw [one_div]
    exact (one_le_inv₀ hr).mpr hr1.le
  by_cases hN1 : n.natAbs = 1
  · have hn1 : n = 1 ∨ n = -1 := by
      rcases Int.natAbs_eq n with h | h
      · left; rw [h, hN1]; norm_num
      · right; rw [h, hN1]; norm_num
    have hR : (1 / r) * (n.natAbs : ℝ) ^ 2 * r ^ n.natAbs = 1 := by
      rw [hN1]
      norm_num
      field_simp [hr.ne']
    have hL : ‖(-1 : ℂ) ^ n * (n : ℂ) ^ 2 * z ^ (n * n - 1)‖ = 1 := by
      rcases hn1 with rfl | rfl
      · norm_num
      · norm_num [zpow_neg]
    rw [hL, hR]
  · have hN2 : 2 ≤ n.natAbs := by omega
    have hexp : (n.natAbs : ℤ) ≤ n * n - 1 := by
      have hN2' : (2 : ℤ) ≤ (n.natAbs : ℤ) := by exact_mod_cast hN2
      have hsq : (n.natAbs : ℤ) ≤ (n.natAbs : ℤ) ^ 2 - 1 := by
        have hprod : 0 ≤ ((n.natAbs : ℤ) - 1) * ((n.natAbs : ℤ) - 2) :=
          mul_nonneg (by omega) (by omega)
        nlinarith
      rwa [hcastN] at hsq
    have hnon : 0 ≤ n * n - 1 := by nlinarith
    have hexp' : n.natAbs ≤ (n * n - 1).toNat := by
      exact_mod_cast (show (n.natAbs : ℤ) ≤ ((n * n - 1).toNat : ℤ) by
        rw [Int.toNat_of_nonneg hnon]
        exact hexp)
    have hzpow : ‖z‖ ^ (n * n - 1) = ‖z‖ ^ ((n * n - 1).toNat) := by
      rw [← zpow_natCast]
      congr 1
      exact (Int.toNat_of_nonneg hnon).symm
    calc
      ‖(-1 : ℂ) ^ n * (n : ℂ) ^ 2 * z ^ (n * n - 1)‖
          = (n.natAbs : ℝ) ^ 2 * ‖z‖ ^ (n * n - 1) := by
            simp [norm_mul, norm_zpow]
      _ = (n.natAbs : ℝ) ^ 2 * ‖z‖ ^ ((n * n - 1).toNat) := by rw [hzpow]
      _ ≤ (n.natAbs : ℝ) ^ 2 * r ^ ((n * n - 1).toNat) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg z) hz _) (sq_nonneg _)
      _ ≤ (n.natAbs : ℝ) ^ 2 * r ^ n.natAbs :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr.le hr1.le hexp') (sq_nonneg _)
      _ ≤ (1 / r) * ((n.natAbs : ℝ) ^ 2 * r ^ n.natAbs) :=
        le_mul_of_one_le_left hbase hle
      _ = (1 / r) * (n.natAbs : ℝ) ^ 2 * r ^ n.natAbs := by ring

/-- Termwise differentiability of the bilateral square theta. -/
lemma theta13_zero_hasDeriv (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ => ch13Theta 0 0 z)
      (∑' n : ℤ, (-1 : ℂ) ^ n * (n : ℂ) ^ 2 * q ^ (n * n - 1)) q := by
  obtain ⟨r, hqr, hr1⟩ := exists_between hq
  have hr : 0 < r := (norm_nonneg q).trans_lt hqr
  have hqmem : q ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hqr
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hr
  let u : ℤ → ℝ := fun n => (1 / r) * (n.natAbs : ℝ) ^ 2 * r ^ n.natAbs
  have hu : Summable u := by
    have hs : Summable (fun j : ℕ => (j : ℝ) ^ 2 * r ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
        (by rwa [Real.norm_eq_abs, abs_of_pos hr])
    have hz : Summable (fun n : ℤ =>
        (n.natAbs : ℝ) ^ 2 * r ^ n.natAbs) := by
      apply Summable.of_nat_of_neg
      · simpa using hs
      · simpa using hs
    refine (hz.div_const r).congr ?_
    intro n
    dsimp [u]
    ring
  unfold ch13Theta
  simp only [ch13Falling, Finset.range_zero, Finset.prod_empty, mul_one,
    mul_zero, zero_mul, add_zero]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℤ) (z : ℂ) => (-1 : ℂ) ^ n * z ^ (n * n))
    (g' := fun (n : ℤ) (z : ℂ) => (-1 : ℂ) ^ n * (n : ℂ) ^ 2 * z ^ (n * n - 1))
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    ?_ ?_ h0mem ?_ hqmem
  · intro n z hz
    have hzpow : HasDerivAt (fun z : ℂ => z ^ (n * n))
        (((n : ℂ) ^ 2) * z ^ (n * n - 1)) z := by
      simpa [pow_two, Int.cast_mul] using
        (hasDerivAt_zpow (n * n) z (Or.inr (mul_self_nonneg n)))
    simpa [mul_assoc] using hzpow.const_mul ((-1 : ℂ) ^ n)
  · intro n z hz
    have hzlt : ‖z‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact theta13_deriv_bound r hr hr1 z hzlt.le n
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    have hnn : n * n ≠ 0 := mul_ne_zero hn hn
    simp [zero_zpow, hnn]

end
end RamanujanLostNotebook.PartI


