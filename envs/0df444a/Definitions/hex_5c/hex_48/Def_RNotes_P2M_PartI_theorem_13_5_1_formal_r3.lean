-- Prove2me | Definitions.hex_5c.hex_48.Def_RNotes_P2M_PartI_theorem_13_5_1_formal_r3
-- name    : RNotes_P2M_PartI_theorem_13_5_1_formal_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:02:22.107412+00:00
-- url     : https://prove2.me/theorems/5c48f45f-8d5c-51d4-b4ab-1e968c0319fe
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_5_1_formal
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_5_1_formal` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_5_1_formal of the rnote repository at 4d5ddaa8.

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_57.hex_bf.Def_RamanujanLostNotebook_PartI_ch13_ch13FormalCoeff
import Definitions.hex_7c.hex_7b.Def_RamanujanLostNotebook_PartI_ch13_ch13FormalTerm
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_d5.hex_1c.Def_RNotes_P2M_PartI_theorem_13_5_1_unique_r3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_5_1_formal`

Title: Every formal z coefficient vanishes.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.5.1, p. 291, eq. (13.5.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology

noncomputable section

-- The regularized exponents are natural numbers by definition.  For the
-- convergence estimate it suffices that they grow at least linearly in
-- the absolute value of the integer index, up to a fixed additive constant.
private lemma c1351_exponent_bound (a n : ℤ) (e : ℕ) :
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
private lemma c1351_falling_bound (n : ℤ) (k : ℕ) :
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
private lemma c1351_major_summable (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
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
private lemma c1351_term_bound (a n : ℤ) (k e : ℕ) (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖(-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + a * n + (e : ℤ)).toNat‖ ≤
      ((n.natAbs : ℝ) + (k : ℝ)) ^ k * r ^ n.natAbs / r ^ (a.natAbs + 1) := by
  let E : ℕ := (n * n + a * n + (e : ℤ)).toNat
  let C : ℕ := a.natAbs + 1
  let A : ℝ := ((n.natAbs : ℝ) + (k : ℝ)) ^ k
  have hE : n.natAbs ≤ E + C := c1351_exponent_bound a n e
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
      mul_le_mul (c1351_falling_bound n k)
        (pow_le_pow_left₀ (norm_nonneg q) hq E)
        (pow_nonneg (norm_nonneg q) _) hA
    _ ≤ A * (r ^ n.natAbs / r ^ C) :=
      mul_le_mul_of_nonneg_left hpow hA
    _ = _ := by ring

-- Every theta series in the recursion is summable on the open unit disk.
private lemma theta_summable (m : ℤ) (k e : ℕ) (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ =>
      (-1 : ℂ) ^ n * ch13Falling n k * q ^ (n * n + m * n + (e : ℤ)).toNat) := by
  have hmax : max ‖q‖ (1/2 : ℝ) < 1 := max_lt hq (by norm_num)
  obtain ⟨r, hr_gt, hr1⟩ := exists_between hmax
  have hr : 0 < r := lt_trans (by norm_num : (0:ℝ) < 1/2) (lt_of_le_of_lt (le_max_right _ _) hr_gt)
  have hq_le : ‖q‖ ≤ r := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr_gt)
  exact Summable.of_norm_bounded
    (c1351_major_summable r hr hr1 k (m.natAbs + 1))
    (fun n => c1351_term_bound m n k e r hr hr1 q hq_le)

-- The triangular number identity `r(r+1)/2 = r(r-1)/2 + r`.
private lemma tri_succ (r : ℕ) : r * (r + 1) / 2 = r * (r - 1) / 2 + r := by
  have h1 : r * (r + 1) / 2 = Nat.choose (r + 1) 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [Nat.mul_comm (r+1) r]
  have h2 : r * (r - 1) / 2 = Nat.choose r 2 := by
    rw [Nat.choose_two_right]
  have hc : Nat.choose (r+1) 2 = Nat.choose r 1 + Nat.choose r 2 := by
    simpa using Nat.choose_succ_succ' r 1
  rw [h1, h2, hc, Nat.choose_one_right]
  omega

-- The exponent of `q` in the formal expansion is the exponent of the theta series.
private lemma exponent_identity (n : ℤ) (r : ℕ) :
    n * n + n + (r : ℤ) * (n + 1) + ((r * (r - 1) / 2 : ℕ) : ℤ)
      = n * n + ((r + 1 : ℕ) : ℤ) * n + ((r * (r + 1) / 2 : ℕ) : ℤ) := by
  rw [tri_succ r]
  push_cast
  ring

-- The formal coefficient term is a finite sum of theta-series terms.
private lemma formalTerm_eq_sum (q : ℂ) (y : ℕ → ℂ) (N : ℕ) (n : ℤ) :
    ch13FormalTerm q y N n =
      ∑ j ∈ Finset.range (N+1), ∑ t ∈ ch13Partitions j,
        ((-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
          (∏ i : Fin j, y (i.val + 1) ^ (t i).val) /
          (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) *
        ((-1 : ℂ) ^ n * ch13Falling n (∑ i : Fin j, (t i).val) *
          q ^ (n * n + ((N - j + 1 : ℕ) : ℤ) * n +
            (((N - j) * (N - j + 1) / 2 : ℕ) : ℤ)).toNat) := by
  unfold ch13FormalTerm
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro t ht
  rw [exponent_identity n (N - j)]
  ring

-- The formal coefficient term is summable on the open unit disk.
private lemma formalTerm_summable (q : ℂ) (y : ℕ → ℂ) (N : ℕ) (hq : ‖q‖ < 1) :
    Summable (ch13FormalTerm q y N) := by
  have hfun : ch13FormalTerm q y N = fun n =>
      ∑ j ∈ Finset.range (N+1), ∑ t ∈ ch13Partitions j,
        ((-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
          (∏ i : Fin j, y (i.val + 1) ^ (t i).val) /
          (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) *
        ((-1 : ℂ) ^ n * ch13Falling n (∑ i : Fin j, (t i).val) *
          q ^ (n * n + ((N - j + 1 : ℕ) : ℤ) * n +
            (((N - j) * (N - j + 1) / 2 : ℕ) : ℤ)).toNat) := by
    funext n
    exact formalTerm_eq_sum q y N n
  rw [hfun]
  apply summable_sum
  intro j hj
  apply summable_sum
  intro t ht
  exact (theta_summable ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
    ((N - j) * (N - j + 1) / 2) q hq).mul_left _

-- Interchanging the bilateral tsum with the finite (j, t) sums turns the
-- formal coefficient into the left side of the recursion (13.5.1).
lemma formalCoeff_eq_rec (q : ℂ) (y : ℕ → ℂ) (N : ℕ) (hq : ‖q‖ < 1) :
    ch13FormalCoeff q y N = ch13Rec q y N := by
  unfold ch13FormalCoeff ch13Rec
  rw [tsum_congr (formalTerm_eq_sum q y N)]
  have hsumm1 : ∀ j ∈ Finset.range (N+1), Summable (fun n : ℤ =>
      ∑ t ∈ ch13Partitions j,
        ((-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
          (∏ i : Fin j, y (i.val + 1) ^ (t i).val) /
          (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) *
        ((-1 : ℂ) ^ n * ch13Falling n (∑ i : Fin j, (t i).val) *
          q ^ (n * n + ((N - j + 1 : ℕ) : ℤ) * n +
            (((N - j) * (N - j + 1) / 2 : ℕ) : ℤ)).toNat)) := by
    intro j hj
    apply summable_sum
    intro t ht
    exact (theta_summable ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
      ((N - j) * (N - j + 1) / 2) q hq).mul_left _
  rw [Summable.tsum_finsetSum (L := SummationFilter.unconditional ℤ) hsumm1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsumm2 : ∀ t ∈ ch13Partitions j, Summable (fun n : ℤ =>
      ((-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
        (∏ i : Fin j, y (i.val + 1) ^ (t i).val) /
        (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))) *
      ((-1 : ℂ) ^ n * ch13Falling n (∑ i : Fin j, (t i).val) *
        q ^ (n * n + ((N - j + 1 : ℕ) : ℤ) * n +
          (((N - j) * (N - j + 1) / 2 : ℕ) : ℤ)).toNat)) := by
    intro t ht
    exact (theta_summable ((N - j + 1 : ℕ) : ℤ) (∑ i : Fin j, (t i).val)
      ((N - j) * (N - j + 1) / 2) q hq).mul_left _
  rw [Summable.tsum_finsetSum hsumm2]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [tsum_mul_left]
  simp only [ch13ThetaScaled]
  ring

theorem theorem_13_5_1_formal (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Summable (ch13FormalTerm q (ch13Y q) N) ∧
    ch13FormalCoeff q (ch13Y q) N = 0 := by
  constructor
  · exact formalTerm_summable q (ch13Y q) N hq
  · rw [formalCoeff_eq_rec q (ch13Y q) N hq]
    exact (theorem_13_5_1_unique q hq).1 N
end
end RamanujanLostNotebook.PartI


