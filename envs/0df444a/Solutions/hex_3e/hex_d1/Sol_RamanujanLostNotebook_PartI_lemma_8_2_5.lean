-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_8_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T19:05:25.206935+00:00
-- url     : https://prove2.me/submissions/dbdeaa84-5fb7-4177-acc3-e33d3c459a33

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_8_2_5`

Title: Difference of two Watson-type series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.5, p. 205, eq. (8.2.15).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators
open Filter Topology

/-- `(a; q)_{n+1} = (a; q)_n * (1 - a q^n)`. -/
lemma qPoch_succ82 (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) := by
  simp [qPoch, Finset.prod_range_succ]

/-- The finite core `J_M(y) = ∑_{n≤M} [M n]_q y^n q^{n(n-1)} (y q^n; q)_{M-n}`. -/
def J82 (q : ℂ) (M : ℕ) (y : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (M + 1),
    RNotes.Upstream.gaussianBinomial q M n * y ^ n * q ^ (n * (n - 1)) *
      qPoch (y * q ^ n) q (M - n)

/-- `J_M(y) = 1` for all `M` and `y`. -/
theorem J82_eq_one (q : ℂ) : ∀ (M : ℕ) (y : ℂ), J82 q M y = 1 := by
  intro M
  induction M with
  | zero =>
    intro y
    simp [J82, qPoch]
  | succ M ih =>
    intro y
    -- Peel off the `n = 0` term of `J_{M+1}(y)`.
    have hpeel : J82 q (M + 1) y = qPoch y q (M + 1)
        + (∑ n ∈ Finset.range (M + 1),
            RNotes.Upstream.gaussianBinomial q (M + 1) (n + 1) * y ^ (n + 1) *
              q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := by
      unfold J82
      conv_lhs => rw [Finset.sum_range_succ']
      have hsum : (∑ n ∈ Finset.range (M + 1),
          RNotes.Upstream.gaussianBinomial q (M + 1) (n + 1) * y ^ (n + 1) *
            q ^ ((n + 1) * ((n + 1) - 1)) * qPoch (y * q ^ (n + 1)) q (M + 1 - (n + 1)))
          = (∑ n ∈ Finset.range (M + 1),
              RNotes.Upstream.gaussianBinomial q (M + 1) (n + 1) * y ^ (n + 1) *
                q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := by
        apply Finset.sum_congr rfl
        intro n hn
        have h1 : (n + 1) * ((n + 1) - 1) = (n + 1) * n := by rw [Nat.add_sub_cancel]
        have h2 : M + 1 - (n + 1) = M - n := by omega
        rw [h1, h2]
      have hf0 : RNotes.Upstream.gaussianBinomial q (M + 1) 0 * y ^ 0 *
          q ^ (0 * (0 - 1)) * qPoch (y * q ^ 0) q (M + 1 - 0) = qPoch y q (M + 1) := by
        simp
      rw [hsum, hf0]
      ring
    -- Apply the complementary Pascal recurrence.
    have hpascal : (∑ n ∈ Finset.range (M + 1),
        RNotes.Upstream.gaussianBinomial q (M + 1) (n + 1) * y ^ (n + 1) *
          q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))
        = (∑ n ∈ Finset.range (M + 1),
            (RNotes.Upstream.gaussianBinomial q M (n + 1) +
              q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n) * y ^ (n + 1) *
              q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [RNotes.Upstream.gaussianBinomial_pascal_left]
    have hsplit : (∑ n ∈ Finset.range (M + 1),
        (RNotes.Upstream.gaussianBinomial q M (n + 1) +
          q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n) * y ^ (n + 1) *
          q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))
        = (∑ n ∈ Finset.range (M + 1),
            RNotes.Upstream.gaussianBinomial q M (n + 1) * y ^ (n + 1) *
              q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))
          + (∑ n ∈ Finset.range (M + 1),
              q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n * y ^ (n + 1) *
                q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    -- First part: `(1 - y q^M) J_M(y)`.
    have hfirst : qPoch y q (M + 1)
        + (∑ n ∈ Finset.range (M + 1),
            RNotes.Upstream.gaussianBinomial q M (n + 1) * y ^ (n + 1) *
              q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))
        = (1 - y * q ^ M) * J82 q M y := by
      have hA : qPoch y q (M + 1)
          + (∑ n ∈ Finset.range (M + 1),
              RNotes.Upstream.gaussianBinomial q M (n + 1) * y ^ (n + 1) *
                q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))
          = (∑ m ∈ Finset.range (M + 2),
              RNotes.Upstream.gaussianBinomial q M m * y ^ m * q ^ (m * (m - 1)) *
                qPoch (y * q ^ m) q (M + 1 - m)) := by
        conv_rhs => rw [Finset.sum_range_succ']
        have hsum : (∑ n ∈ Finset.range (M + 1),
            RNotes.Upstream.gaussianBinomial q M (n + 1) * y ^ (n + 1) *
              q ^ ((n + 1) * ((n + 1) - 1)) * qPoch (y * q ^ (n + 1)) q (M + 1 - (n + 1)))
            = (∑ n ∈ Finset.range (M + 1),
                RNotes.Upstream.gaussianBinomial q M (n + 1) * y ^ (n + 1) *
                  q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := by
          apply Finset.sum_congr rfl
          intro n hn
          have h1 : (n + 1) * ((n + 1) - 1) = (n + 1) * n := by rw [Nat.add_sub_cancel]
          have h2 : M + 1 - (n + 1) = M - n := by omega
          rw [h1, h2]
        have hf0 : RNotes.Upstream.gaussianBinomial q M 0 * y ^ 0 *
            q ^ (0 * (0 - 1)) * qPoch (y * q ^ 0) q (M + 1 - 0) = qPoch y q (M + 1) := by
          simp
        rw [hsum, hf0]
        ring
      rw [hA]
      rw [show J82 q M y = ∑ m ∈ Finset.range (M + 1),
          RNotes.Upstream.gaussianBinomial q M m * y ^ m * q ^ (m * (m - 1)) *
            qPoch (y * q ^ m) q (M - m) by rfl]
      rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_range_succ]
      have hzero : RNotes.Upstream.gaussianBinomial q M (M + 1) * y ^ (M + 1) *
          q ^ ((M + 1) * ((M + 1) - 1)) * qPoch (y * q ^ (M + 1)) q (M + 1 - (M + 1)) = 0 := by
        rw [RNotes.Upstream.gaussianBinomial_eq_zero_of_lt q (by omega : M < M + 1)]
        simp
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro m hm
      have hmM : m ≤ M := by simpa using Finset.mem_range.mp hm
      rw [show M + 1 - m = (M - m) + 1 by omega]
      rw [qPoch_succ82]
      rw [show y * q ^ m * q ^ (M - m) = y * q ^ M by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmM]]
      ring
    -- Second part: `y q^M J_M(yq)`.
    have hsecond : (∑ n ∈ Finset.range (M + 1),
        q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n * y ^ (n + 1) *
          q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))
        = y * q ^ M * J82 q M (y * q) := by
      rw [show J82 q M (y * q) = ∑ n ∈ Finset.range (M + 1),
          RNotes.Upstream.gaussianBinomial q M n * (y * q) ^ n * q ^ (n * (n - 1)) *
            qPoch ((y * q) * q ^ n) q (M - n) by rfl]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hnM : n ≤ M := by simpa using Finset.mem_range.mp hn
      have hexp1 : (n + 1) * n = n * (n - 1) + 2 * n := by
        cases n with
        | zero => ring
        | succ n =>
          rw [Nat.succ_sub_one]
          ring
      have hexp : M - n + (n + 1) * n = M + n + n * (n - 1) := by
        rw [hexp1]
        omega
      have hpow : q ^ (M - n) * q ^ ((n + 1) * n) = q ^ M * q ^ n * q ^ (n * (n - 1)) := by
        rw [← pow_add, hexp, pow_add, pow_add]
      have hy : y ^ (n + 1) = y * y ^ n := by rw [pow_succ]; ring
      have hyq : y * q ^ (n + 1) = (y * q) * q ^ n := by rw [pow_succ]; ring
      have hyqn : (y * q) ^ n = y ^ n * q ^ n := mul_pow _ _ _
      calc
        q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n * y ^ (n + 1) *
            q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)
            = (q ^ (M - n) * q ^ ((n + 1) * n)) * y ^ (n + 1) *
              RNotes.Upstream.gaussianBinomial q M n * qPoch (y * q ^ (n + 1)) q (M - n) := by ring
        _ = (q ^ M * q ^ n * q ^ (n * (n - 1))) * (y * y ^ n) *
              RNotes.Upstream.gaussianBinomial q M n * qPoch ((y * q) * q ^ n) q (M - n) := by
              rw [hpow, hy, hyq]
        _ = y * q ^ M *
              (RNotes.Upstream.gaussianBinomial q M n * (y * q) ^ n * q ^ (n * (n - 1)) *
                qPoch ((y * q) * q ^ n) q (M - n)) := by rw [hyqn]; ring
    calc
      J82 q (M + 1) y
          = qPoch y q (M + 1)
              + (∑ n ∈ Finset.range (M + 1),
                  RNotes.Upstream.gaussianBinomial q (M + 1) (n + 1) * y ^ (n + 1) *
                    q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := hpeel
      _ = qPoch y q (M + 1)
              + (∑ n ∈ Finset.range (M + 1),
                  (RNotes.Upstream.gaussianBinomial q M (n + 1) +
                    q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n) * y ^ (n + 1) *
                    q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := by rw [hpascal]
      _ = qPoch y q (M + 1)
              + ((∑ n ∈ Finset.range (M + 1),
                    RNotes.Upstream.gaussianBinomial q M (n + 1) * y ^ (n + 1) *
                      q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))
                  + (∑ n ∈ Finset.range (M + 1),
                      q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n * y ^ (n + 1) *
                        q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n))) := by rw [hsplit]
      _ = (qPoch y q (M + 1)
              + (∑ n ∈ Finset.range (M + 1),
                  RNotes.Upstream.gaussianBinomial q M (n + 1) * y ^ (n + 1) *
                    q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)))
            + (∑ n ∈ Finset.range (M + 1),
                q ^ (M - n) * RNotes.Upstream.gaussianBinomial q M n * y ^ (n + 1) *
                  q ^ ((n + 1) * n) * qPoch (y * q ^ (n + 1)) q (M - n)) := by ring
      _ = (1 - y * q ^ M) * J82 q M y + y * q ^ M * J82 q M (y * q) := by rw [hfirst, hsecond]
    rw [ih y, ih (y * q)]
    ring

/-- The finite core `F` in division form, from `J_M(x q^2) = 1`. -/
theorem core_F82 (q x : ℂ) (M : ℕ) (hq : ‖q‖ < 1)
    (hx : ∀ k : ℕ, x * q ^ (k + 1) ≠ 1) :
    ∑ j ∈ Finset.range (M + 1), x ^ j * q ^ (j * (j + 1)) /
        (qPoch q q j * qPoch q q (M - j) * qPoch (x * q) q (j + 1))
      = 1 / (qPoch q q M * qPoch (x * q) q (M + 1)) := by
  have qPoch_eq : ∀ (p : ℂ) (n : ℕ), qPoch p q n = RNotes.Upstream.finiteQPoch p q n := by
    intro p n
    rw [RNotes.finiteQPoch_eq_prod_range]
    rfl
  have hq0 : ∀ n : ℕ, qPoch q q n ≠ 0 := by
    intro n
    rw [qPoch_eq]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq n
  have hxq0 : ∀ n : ℕ, qPoch (x * q) q n ≠ 0 := by
    intro n
    rw [qPoch]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have h := hx k
    rw [pow_succ'] at h
    simpa [mul_assoc] using sub_ne_zero.mpr h.symm
  have hsplit : ∀ j : ℕ, j ≤ M → qPoch (x * q) q (M + 1) =
      qPoch (x * q) q (j + 1) * qPoch (x * q ^ (j + 2)) q (M - j) := by
    intro j hjle
    rw [qPoch, qPoch, qPoch]
    rw [show M + 1 = (j + 1) + (M - j) by omega]
    rw [Finset.prod_range_add]
    have hprod : (∏ k ∈ Finset.range (M - j), (1 - x * q * q ^ (j + 1 + k)))
        = (∏ k ∈ Finset.range (M - j), (1 - x * q ^ (j + 2) * q ^ k)) := by
      apply Finset.prod_congr rfl
      intro k hk
      congr 1
      rw [pow_add]
      ring
    rw [hprod]
  have hterm : ∀ j ∈ Finset.range (M + 1),
      RNotes.Upstream.gaussianBinomial q M j * (x * q ^ 2) ^ j * q ^ (j * (j - 1)) *
        qPoch (x * q ^ 2 * q ^ j) q (M - j)
      = (qPoch q q M * qPoch (x * q) q (M + 1)) *
        (x ^ j * q ^ (j * (j + 1)) /
          (qPoch q q j * qPoch q q (M - j) * qPoch (x * q) q (j + 1))) := by
    intro j hj
    have hjle : j ≤ M := by simpa using Finset.mem_range.mp hj
    have hqPoch_h : ∀ n : ℕ, qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
      intro n
      rw [qPoch_eq]
      exact RNotesQseries.qPoch_q_eq_qPochhammer q n
    have hgB : RNotes.Upstream.gaussianBinomial q M j =
        qPoch q q M / (qPoch q q j * qPoch q q (M - j)) := by
      have h := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer q M j hjle
      rw [← hqPoch_h M, ← hqPoch_h j, ← hqPoch_h (M - j)] at h
      rw [eq_div_iff (mul_ne_zero (hq0 j) (hq0 (M - j)))]
      simpa [mul_assoc] using h
    have hpow : (x * q ^ 2) ^ j * q ^ (j * (j - 1)) = x ^ j * q ^ (j * (j + 1)) := by
      rw [mul_pow, ← pow_mul]
      rw [show x ^ j * q ^ (2 * j) * q ^ (j * (j - 1)) =
          x ^ j * (q ^ (2 * j) * q ^ (j * (j - 1))) by rw [mul_assoc]]
      rw [← pow_add]
      congr 1
      cases j with
      | zero => ring
      | succ j =>
        rw [Nat.succ_sub_one]
        ring
    have hqsplit : qPoch (x * q ^ 2 * q ^ j) q (M - j) =
        qPoch (x * q) q (M + 1) / qPoch (x * q) q (j + 1) := by
      rw [hsplit j hjle]
      rw [eq_div_iff (hxq0 (j + 1))]
      rw [mul_comm]
      rw [show x * q ^ 2 * q ^ j = x * q ^ (j + 2) by rw [pow_add]; ring]
    calc
      RNotes.Upstream.gaussianBinomial q M j * (x * q ^ 2) ^ j * q ^ (j * (j - 1)) *
          qPoch (x * q ^ 2 * q ^ j) q (M - j)
          = (qPoch q q M / (qPoch q q j * qPoch q q (M - j))) *
              ((x * q ^ 2) ^ j * q ^ (j * (j - 1))) *
              qPoch (x * q ^ 2 * q ^ j) q (M - j) := by rw [hgB]; ring
      _ = (qPoch q q M / (qPoch q q j * qPoch q q (M - j))) *
              (x ^ j * q ^ (j * (j + 1))) *
              (qPoch (x * q) q (M + 1) / qPoch (x * q) q (j + 1)) := by
            rw [hpow, hqsplit]
      _ = (qPoch q q M * qPoch (x * q) q (M + 1)) *
              (x ^ j * q ^ (j * (j + 1)) /
                (qPoch q q j * qPoch q q (M - j) * qPoch (x * q) q (j + 1))) := by
            field_simp [hq0 j, hq0 (M - j), hxq0 (j + 1)]
  have hJ := J82_eq_one q M (x * q ^ 2)
  unfold J82 at hJ
  rw [Finset.sum_congr rfl hterm] at hJ
  rw [← Finset.mul_sum] at hJ
  have hC : qPoch q q M * qPoch (x * q) q (M + 1) ≠ 0 :=
    mul_ne_zero (hq0 M) (hxq0 (M + 1))
  rw [eq_div_iff hC]
  rw [mul_comm]
  exact hJ

/-- Algebraic core of the diagonal term `f (j+1, k)`. -/
lemma diag_term82 (a x q P K X Y : ℂ) (j k A T : ℕ) (ha : a ≠ 0) (hx : x ≠ 0)
    (hP : P ≠ 0) (hK : K ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) (hu : 1 - q * q ^ j ≠ 0) :
    x⁻¹ * ((-1 : ℂ) ^ (j + 1) * a ^ (2 * (j + 1)) * (x / a) ^ (j + 1) * q ^ (3 * A + j + 1) /
          (P * (1 - q * q ^ j) * X * Y) -
        (-1 : ℂ) ^ (j + 1) * a ^ (2 * (j + 1)) * (x / a) ^ (j + 1) * q ^ (3 * A + 2 * j + 2) /
          (P * (1 - q * q ^ j) * X * Y)) * Y *
      ((-1 : ℂ) ^ k * a ^ k * q ^ (T + (j + 1) * k) / K)
    = (-1 : ℂ) ^ (j + k + 1) * a ^ (j + k + 1) * q ^ (A + T + j * k + j + k + 1) *
        (x ^ j * q ^ (2 * A) / (P * K * X)) := by
  have hq1 : q ^ (3 * A + 2 * j + 2) = q ^ (3 * A + j + 1) * (q * q ^ j) := by ring
  have hqj : q * q ^ j = q ^ (j + 1) := by rw [pow_succ']
  have hu' : 1 - q ^ (j + 1) ≠ 0 := by rw [← hqj]; exact hu
  rw [hq1, hqj, div_pow]
  field_simp [ha, hx, hP, hK, hX, hY, hu', pow_ne_zero (j + 1) ha]
  ring

/-- Algebraic core of `hright`. -/
lemma diag_right82 (c1 c2 q P X : ℂ) (M N : ℕ) (hP : P ≠ 0) (hX : X ≠ 0)
    (hu : 1 - q * q ^ M ≠ 0) :
    c1 * c2 * q ^ N * (1 / (P * X)) =
      c1 * c2 * q ^ N / (P * (1 - q * q ^ M) * X) -
        c1 * c2 * q ^ (N + (M + 1)) / (P * (1 - q * q ^ M) * X) := by
  rw [pow_add, pow_succ' q M]
  field_simp [hP, hX, hu]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
theorem solution (q a b : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (haq : ∀ k : ℕ, a * q ^ (k + 1) ≠ 1)
    (habq : ∀ k : ℕ, (a / b) * q ^ (k + 1) ≠ 1) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n)) ∧ Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (a * q / b) q n)) ∧
    Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n - 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) ∧ Summable (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) ∧
      (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n)) n) / qPochInf (a * q) q -
      (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (a * q / b) q n)) n) / qPochInf (a * q) q =
      b / a * (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n - 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) n) - b / a * (∑' n : ℕ, (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n * q ^ (n * (3 * n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)) n) := by
  let x : ℂ := a / b
  have hx : a * q / b = x * q := by
    simp [x]
    ring
  -- W0: bridges and nonvanishing.
  have qPoch_eq : ∀ (p : ℂ) (n : ℕ), qPoch p q n = RNotes.Upstream.finiteQPoch p q n := by
    intro p n
    rw [RNotes.finiteQPoch_eq_prod_range]
    rfl
  have qPochInf_eq : ∀ (p : ℂ), qPochInf p q = RNotes.qPochhammerInfinity p q := by
    intro p
    rfl
  have hq0 : ∀ n : ℕ, qPoch q q n ≠ 0 := by
    intro n
    rw [qPoch_eq]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq n
  have hqpow_ne_one : ∀ n : ℕ, q ^ (n + 1) ≠ 1 := by
    intro n h
    have hnorm : ‖q‖ ^ (n + 1) = 1 := by
      rw [← norm_pow, h]
      simp
    have hlt : ‖q‖ ^ (n + 1) < 1 :=
      pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    exact (ne_of_lt hlt) hnorm
  have haxq0 : ∀ n : ℕ, qPoch (a * q) q n ≠ 0 := by
    intro n
    rw [qPoch]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have h := haq k
    rw [pow_succ'] at h
    simpa [mul_assoc] using sub_ne_zero.mpr h.symm
  have hxq0 : ∀ n : ℕ, qPoch (x * q) q n ≠ 0 := by
    intro n
    rw [qPoch]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have h := habq k
    rw [pow_succ'] at h
    simpa [mul_assoc] using sub_ne_zero.mpr h.symm
  have haxq0' : ∀ n : ℕ, RNotes.Upstream.finiteQPoch (a * q) q n ≠ 0 := by
    intro n
    rw [← qPoch_eq]
    exact haxq0 n
  have haqInf : qPochInf (a * q) q ≠ 0 := by
    rw [qPochInf_eq]
    exact RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (a * q) q hq haxq0'
  -- The four summands.
  let s1 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2) /
    (qPoch q q n * qPoch (a * q / b) q n)
  let s2 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1) / 2 + n) /
    (qPoch q q n * qPoch (a * q / b) q n)
  let t1 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n *
    q ^ (n * (3 * n - 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)
  let t2 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * a ^ (2 * n) * (b⁻¹) ^ n *
    q ^ (n * (3 * n + 1) / 2) / (qPoch q q n * qPoch (a * q / b) q n * qPoch (a * q) q n)
  -- W1: summability of `s1` by the ratio test.
  have hs1 : Summable s1 := by
    let ρ1 : ℕ → ℂ := fun n => -a * q ^ (n + 1) / ((1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)))
    have hqpow_tendsto : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      simpa [pow_succ] using h0.mul tendsto_const_nhds
    have hρ1_tendsto : Tendsto ρ1 atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ => -a * q ^ (n + 1)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-a : ℂ)) atTop (𝓝 (-a))).mul
          hqpow_tendsto
        simpa [neg_mul] using h
      have h1 : Tendsto (fun n : ℕ => 1 - q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hqpow_tendsto
      have h2 : Tendsto (fun n : ℕ => 1 - x * q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hqpow_tendsto)
      have hden : Tendsto (fun n : ℕ => (1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)))
          atTop (𝓝 1) := by
        simpa using h1.mul h2
      have hdiv := hnum.div hden one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hρ1_norm : Tendsto (fun n : ℕ => ‖ρ1 n‖) atTop (𝓝 0) := by
      simpa using hρ1_tendsto.norm
    have hρ1_le : ∀ᶠ n : ℕ in atTop, ‖ρ1 n‖ ≤ (1 / 2 : ℝ) :=
      hρ1_norm.eventually (Iic_mem_nhds (by norm_num))
    have hs1_ratio : ∀ n : ℕ, s1 (n + 1) = s1 n * ρ1 n := by
      intro n
      have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
        rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring]
        rw [Nat.add_mul_div_left (n * (n + 1)) (n + 1) (by norm_num : 0 < 2)]
      have hqne : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (hqpow_ne_one n).symm
      have hxne : 1 - x * q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (habq n).symm
      have hqq : q * q ^ n = q ^ (n + 1) := by rw [pow_succ']
      have hxqq : x * q * q ^ n = x * q ^ (n + 1) := by rw [mul_assoc, ← pow_succ']
      unfold s1 ρ1
      rw [hx, qPoch_succ82, qPoch_succ82]
      rw [hqq, hxqq]
      rw [htri, pow_add, pow_succ, pow_succ]
      field_simp [hq0 n, hxq0 n, hqne, hxne]
      ring
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [hρ1_le] with n hn
    rw [hs1_ratio n, norm_mul]
    calc
      ‖s1 n‖ * ‖ρ1 n‖ ≤ ‖s1 n‖ * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖s1 n‖ := by ring
  -- W1: summability of `s2`.
  have hs2 : Summable s2 := by
    let ρ2 : ℕ → ℂ := fun n => -a * q ^ (n + 2) / ((1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)))
    have hqpow_tendsto : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      simpa [pow_succ] using h0.mul tendsto_const_nhds
    have hqpow2_tendsto : Tendsto (fun n : ℕ => q ^ (n + 2)) atTop (𝓝 0) := by
      simpa [pow_succ] using hqpow_tendsto.mul tendsto_const_nhds
    have hρ2_tendsto : Tendsto ρ2 atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ => -a * q ^ (n + 2)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => -a) atTop (𝓝 (-a))).mul
          hqpow2_tendsto
        rw [mul_zero] at h
        exact h
      have h1 : Tendsto (fun n : ℕ => 1 - q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hqpow_tendsto
      have h2 : Tendsto (fun n : ℕ => 1 - x * q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hqpow_tendsto)
      have hden : Tendsto (fun n : ℕ => (1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)))
          atTop (𝓝 1) := by
        simpa using h1.mul h2
      have hdiv := hnum.div hden one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hρ2_norm : Tendsto (fun n : ℕ => ‖ρ2 n‖) atTop (𝓝 0) := by
      simpa using hρ2_tendsto.norm
    have hρ2_le : ∀ᶠ n : ℕ in atTop, ‖ρ2 n‖ ≤ (1 / 2 : ℝ) :=
      hρ2_norm.eventually (Iic_mem_nhds (by norm_num))
    have hs2_ratio : ∀ n : ℕ, s2 (n + 1) = s2 n * ρ2 n := by
      intro n
      have htri2 : (n + 1) * (n + 2) / 2 + (n + 1) = n * (n + 1) / 2 + n + (n + 2) := by
        have h1 : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
          rw [show (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) by ring]
          rw [Nat.add_mul_div_left (n * (n + 1)) (n + 1) (by norm_num : 0 < 2)]
        rw [h1]
        ring
      have hqne : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (hqpow_ne_one n).symm
      have hxne : 1 - x * q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (habq n).symm
      have hqq : q * q ^ n = q ^ (n + 1) := by rw [pow_succ']
      have hxqq : x * q * q ^ n = x * q ^ (n + 1) := by rw [mul_assoc, ← pow_succ']
      unfold s2 ρ2
      rw [hx, qPoch_succ82, qPoch_succ82]
      rw [hqq, hxqq]
      rw [htri2, pow_add, pow_succ, pow_succ]
      field_simp [hq0 n, hxq0 n, hqne, hxne]
      ring
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [hρ2_le] with n hn
    rw [hs2_ratio n, norm_mul]
    calc
      ‖s2 n‖ * ‖ρ2 n‖ ≤ ‖s2 n‖ * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖s2 n‖ := by ring
  -- W1: summability of `t1`.
  have ht1 : Summable t1 := by
    let ρ3 : ℕ → ℂ := fun n => -a ^ 2 * b⁻¹ * q ^ (3 * n + 1) /
      ((1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)) * (1 - a * q ^ (n + 1)))
    have hqpow_tendsto : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      simpa [pow_succ] using h0.mul tendsto_const_nhds
    have hqpow3_tendsto : Tendsto (fun n : ℕ => q ^ (3 * n + 1)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => q ^ (3 * n)) atTop (𝓝 0) := by
        have hq3 : ‖q ^ 3‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
        exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq3).congr
          (fun n => (pow_mul q 3 n).symm)
      simpa [pow_succ] using h3.mul tendsto_const_nhds
    have hρ3_tendsto : Tendsto ρ3 atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ => -a ^ 2 * b⁻¹ * q ^ (3 * n + 1)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-a ^ 2 * b⁻¹)) atTop
          (𝓝 (-a ^ 2 * b⁻¹))).mul hqpow3_tendsto
        rw [mul_zero] at h
        exact h
      have h1 : Tendsto (fun n : ℕ => 1 - q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hqpow_tendsto
      have h2 : Tendsto (fun n : ℕ => 1 - x * q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hqpow_tendsto)
      have h3 : Tendsto (fun n : ℕ => 1 - a * q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hqpow_tendsto)
      have hden : Tendsto (fun n : ℕ =>
          (1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)) * (1 - a * q ^ (n + 1)))
          atTop (𝓝 1) := by
        simpa using (h1.mul h2).mul h3
      have hdiv := hnum.div hden one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hρ3_norm : Tendsto (fun n : ℕ => ‖ρ3 n‖) atTop (𝓝 0) := by
      simpa using hρ3_tendsto.norm
    have hρ3_le : ∀ᶠ n : ℕ in atTop, ‖ρ3 n‖ ≤ (1 / 2 : ℝ) :=
      hρ3_norm.eventually (Iic_mem_nhds (by norm_num))
    have ht1_ratio : ∀ n : ℕ, t1 (n + 1) = t1 n * ρ3 n := by
      intro n
      have htri3 : (n + 1) * (3 * (n + 1) - 1) / 2 = n * (3 * n - 1) / 2 + (3 * n + 1) := by
        cases n with
        | zero => norm_num
        | succ m =>
          have e1 : 3 * (m + 1 + 1) - 1 = 3 * m + 5 := by omega
          have e2 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
          rw [e1, e2, show (m + 1 + 1) * (3 * m + 5)
              = (m + 1) * (3 * m + 2) + 2 * (3 * (m + 1) + 1) by ring]
          rw [Nat.add_mul_div_left ((m + 1) * (3 * m + 2)) (3 * (m + 1) + 1)
              (by norm_num : 0 < 2)]
      have hP1 : qPoch q q (n + 1) = qPoch q q n * (1 - q ^ (n + 1)) := by
        rw [qPoch_succ82]; ring
      have hP2 : qPoch (x * q) q (n + 1) = qPoch (x * q) q n * (1 - x * q ^ (n + 1)) := by
        rw [qPoch_succ82]; ring
      have hP3 : qPoch (a * q) q (n + 1) = qPoch (a * q) q n * (1 - a * q ^ (n + 1)) := by
        rw [qPoch_succ82]; ring
      have hE : q ^ ((n + 1) * (3 * (n + 1) - 1) / 2)
          = q ^ (n * (3 * n - 1) / 2) * q ^ (3 * n + 1) := by
        rw [htri3, pow_add]
      have hA : a ^ (2 * (n + 1)) = a ^ (2 * n) * a ^ 2 := by ring
      have hqne : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (hqpow_ne_one n).symm
      have hxne : 1 - x * q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (habq n).symm
      have hane : 1 - a * q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (haq n).symm
      unfold t1 ρ3
      rw [hx, hP1, hP2, hP3, hE, hA, pow_succ (-1 : ℂ) n, pow_succ b⁻¹ n]
      field_simp [hq0 n, hxq0 n, haxq0 n, hqne, hxne, hane]
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [hρ3_le] with n hn
    rw [ht1_ratio n, norm_mul]
    calc
      ‖t1 n‖ * ‖ρ3 n‖ ≤ ‖t1 n‖ * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖t1 n‖ := by ring
  -- W1: summability of `t2`.
  have ht2 : Summable t2 := by
    let ρ4 : ℕ → ℂ := fun n => -a ^ 2 * b⁻¹ * q ^ (3 * n + 2) /
      ((1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)) * (1 - a * q ^ (n + 1)))
    have hqpow_tendsto : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      simpa [pow_succ] using h0.mul tendsto_const_nhds
    have hqpow3_tendsto : Tendsto (fun n : ℕ => q ^ (3 * n + 2)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => q ^ (3 * n)) atTop (𝓝 0) := by
        have hq3 : ‖q ^ 3‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
        exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq3).congr
          (fun n => (pow_mul q 3 n).symm)
      simpa [pow_add, pow_two] using h3.mul (tendsto_const_nhds.mul tendsto_const_nhds)
    have hρ4_tendsto : Tendsto ρ4 atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ => -a ^ 2 * b⁻¹ * q ^ (3 * n + 2)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-a ^ 2 * b⁻¹)) atTop
          (𝓝 (-a ^ 2 * b⁻¹))).mul hqpow3_tendsto
        rw [mul_zero] at h
        exact h
      have h1 : Tendsto (fun n : ℕ => 1 - q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hqpow_tendsto
      have h2 : Tendsto (fun n : ℕ => 1 - x * q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hqpow_tendsto)
      have h3 : Tendsto (fun n : ℕ => 1 - a * q ^ (n + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hqpow_tendsto)
      have hden : Tendsto (fun n : ℕ =>
          (1 - q ^ (n + 1)) * (1 - x * q ^ (n + 1)) * (1 - a * q ^ (n + 1)))
          atTop (𝓝 1) := by
        simpa using (h1.mul h2).mul h3
      have hdiv := hnum.div hden one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hρ4_norm : Tendsto (fun n : ℕ => ‖ρ4 n‖) atTop (𝓝 0) := by
      simpa using hρ4_tendsto.norm
    have hρ4_le : ∀ᶠ n : ℕ in atTop, ‖ρ4 n‖ ≤ (1 / 2 : ℝ) :=
      hρ4_norm.eventually (Iic_mem_nhds (by norm_num))
    have ht2_ratio : ∀ n : ℕ, t2 (n + 1) = t2 n * ρ4 n := by
      intro n
      have htri4 : (n + 1) * (3 * (n + 1) + 1) / 2 = n * (3 * n + 1) / 2 + (3 * n + 2) := by
        rw [show (n + 1) * (3 * (n + 1) + 1) = n * (3 * n + 1) + 2 * (3 * n + 2) by ring]
        rw [Nat.add_mul_div_left (n * (3 * n + 1)) (3 * n + 2) (by norm_num : 0 < 2)]
      have hP1 : qPoch q q (n + 1) = qPoch q q n * (1 - q ^ (n + 1)) := by
        rw [qPoch_succ82]; ring
      have hP2 : qPoch (x * q) q (n + 1) = qPoch (x * q) q n * (1 - x * q ^ (n + 1)) := by
        rw [qPoch_succ82]; ring
      have hP3 : qPoch (a * q) q (n + 1) = qPoch (a * q) q n * (1 - a * q ^ (n + 1)) := by
        rw [qPoch_succ82]; ring
      have hE : q ^ ((n + 1) * (3 * (n + 1) + 1) / 2)
          = q ^ (n * (3 * n + 1) / 2) * q ^ (3 * n + 2) := by
        rw [htri4, pow_add]
      have hA : a ^ (2 * (n + 1)) = a ^ (2 * n) * a ^ 2 := by ring
      have hqne : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (hqpow_ne_one n).symm
      have hxne : 1 - x * q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (habq n).symm
      have hane : 1 - a * q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr (haq n).symm
      unfold t2 ρ4
      rw [hx, hP1, hP2, hP3, hE, hA, pow_succ (-1 : ℂ) n, pow_succ b⁻¹ n]
      field_simp [hq0 n, hxq0 n, haxq0 n, hqne, hxne, hane]
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [hρ4_le] with n hn
    rw [ht2_ratio n, norm_mul]
    calc
      ‖t2 n‖ * ‖ρ4 n‖ ≤ ‖t2 n‖ * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖t2 n‖ := by ring
  -- W4: Euler row.
  let e : ℕ → ℕ → ℂ := fun n k =>
    (-1 : ℂ) ^ k * a ^ k * q ^ (k * (k + 1) / 2 + n * k) / qPoch q q k
  have he_factor : ∀ n k : ℕ, e n k = q ^ (n * k) *
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q) k := by
    intro n k
    unfold e RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm
    rw [RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular]
    rw [qPoch_eq]
    have hq0k : RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
      RNotes.finiteEulerPochhammer_ne_zero q hq k
    have hexp : k * (k + 1) / 2 + n * k = n * k + k + k * (k - 1) / 2 := by
      have h1 : k * (k + 1) = k * (k - 1) + 2 * k := by
        cases k with
        | zero => ring
        | succ k => rw [Nat.succ_sub_one]; ring
      rw [h1, Nat.add_mul_div_left (k * (k - 1)) k (by norm_num : 0 < 2)]
      ring
    rw [mul_pow, hexp, pow_add, pow_add]
    ring
  have heuler_eq : ∀ n k : ℕ,
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q ^ (n + 1)) k = e n k := by
    intro n k
    rw [he_factor n k]
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm
    rw [RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular]
    rw [mul_pow, mul_pow]
    have hexp : (n + 1) * k + k * (k - 1) / 2 = n * k + k + k * (k - 1) / 2 := by ring
    rw [← pow_mul]
    rw [show (-1 : ℂ) ^ k * (a ^ k * q ^ ((n + 1) * k)) * q ^ (k * (k - 1) / 2)
        = (-1 : ℂ) ^ k * a ^ k * (q ^ ((n + 1) * k) * q ^ (k * (k - 1) / 2)) by ring]
    rw [← pow_add, hexp, pow_add, pow_add]
    ring
  have he_bound : ∀ n k : ℕ, ‖e n k‖ ≤
      ‖RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q) k‖ := by
    intro n k
    rw [he_factor n k, norm_mul]
    have hqpow : ‖q ^ (n * k)‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    calc
      ‖q ^ (n * k)‖ *
          ‖RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q) k‖
          ≤ 1 * ‖RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q) k‖ :=
        mul_le_mul_of_nonneg_right hqpow (norm_nonneg _)
      _ = ‖RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q) k‖ := one_mul _
  have hrow : ∀ n : ℕ, HasSum (e n) (qPochInf (a * q ^ (n + 1)) q) := by
    intro n
    have hsum := RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm_summable
      q (a * q ^ (n + 1)) hq
    have hval := RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product
      q (a * q ^ (n + 1)) hq
    have h : HasSum
        (RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q ^ (n + 1)))
        (qPochInf (a * q ^ (n + 1)) q) := by
      rw [qPochInf_eq, ← hval]
      exact hsum.hasSum
    refine h.congr_fun (fun k => ?_)
    have hexp : (n + 1) * k + k * (k - 1) / 2 = k * (k + 1) / 2 + n * k := by
      have h1 : k * (k + 1) = k * (k - 1) + 2 * k := by
        cases k with
        | zero => ring
        | succ k => rw [Nat.succ_sub_one]; ring
      rw [h1, Nat.add_mul_div_left (k * (k - 1)) k (by norm_num : 0 < 2)]
      ring
    show (-1 : ℂ) ^ k * a ^ k * q ^ (k * (k + 1) / 2 + n * k) / qPoch q q k =
      (-1 : ℂ) ^ k * (a * q ^ (n + 1)) ^ k *
        q ^ RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular k /
          RNotes.Upstream.finiteQPoch q q k
    rw [RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular, qPoch_eq, ← hexp,
      pow_add q ((n + 1) * k) (k * (k - 1) / 2), mul_pow, ← pow_mul]
    ring
  have hsplit_inf : ∀ n : ℕ,
      qPochInf (a * q) q = qPoch (a * q) q n * qPochInf (a * q ^ (n + 1)) q := by
    intro n
    simp only [qPochInf_eq]
    rw [RNotes.qPochhammerInfinity_eq_finite_mul_shift (a * q) q hq n]
    rw [qPoch_eq]
    rw [show a * q * q ^ n = a * q ^ (n + 1) by rw [mul_assoc, ← pow_succ']]
  -- W5: double series and resummation.
  let c : ℕ → ℂ := fun n => (b / a) * (t1 n - t2 n) * qPoch (a * q) q n
  let f : ℕ × ℕ → ℂ := fun p => c p.1 * e p.1 p.2
  have hc_norm_summable : Summable (fun n => ‖c n‖) := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _
      (RNotes.tendsto_finiteQPoch_atTop (a * q) q hq)).exists_norm_le
    have hB' : ∀ n : ℕ, ‖qPoch (a * q) q n‖ ≤ B := fun n => by
      rw [qPoch_eq]
      exact hB _ ⟨n, rfl⟩
    have hbound : ∀ n : ℕ, ‖c n‖ ≤ ‖b / a‖ * (‖t1 n‖ + ‖t2 n‖) * B := by
      intro n
      show ‖(b / a) * (t1 n - t2 n) * qPoch (a * q) q n‖ ≤ _
      rw [norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
        (hB' n) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hsum : Summable (fun n => ‖b / a‖ * (‖t1 n‖ + ‖t2 n‖) * B) :=
      ((ht1.norm.add ht2.norm).mul_left ‖b / a‖).mul_right B
    exact hsum.of_norm_bounded (fun n => by simpa using hbound n)
  have hf_summable : Summable f := by
    have he_summable : Summable
        (fun k => RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q) k) :=
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm_summable q (a * q) hq
    have hmajor : Summable (fun p : ℕ × ℕ =>
        ‖c p.1‖ * ‖RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm q (a * q) p.2‖) :=
      hc_norm_summable.mul_of_nonneg he_summable.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    apply hmajor.of_norm_bounded
    rintro ⟨n, k⟩
    simp only [f]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (he_bound n k) (norm_nonneg _)
  have hrows : ∑' p : ℕ × ℕ, f p =
      qPochInf (a * q) q * ∑' n : ℕ, (b / a) * (t1 n - t2 n) := by
    calc
      ∑' p : ℕ × ℕ, f p = ∑' n : ℕ, ∑' k : ℕ, f (n, k) := hf_summable.tsum_prod
      _ = ∑' n : ℕ, c n * qPochInf (a * q ^ (n + 1)) q := by
        apply tsum_congr
        intro n
        change ∑' k : ℕ, c n * e n k = c n * qPochInf (a * q ^ (n + 1)) q
        rw [tsum_mul_left, (hrow n).tsum_eq]
      _ = ∑' n : ℕ, c n * (qPochInf (a * q) q / qPoch (a * q) q n) := by
        apply tsum_congr
        intro n
        rw [hsplit_inf n]
        field_simp [haxq0 n]
      _ = qPochInf (a * q) q * ∑' n : ℕ, c n / qPoch (a * q) q n := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        ring
      _ = qPochInf (a * q) q * ∑' n : ℕ, (b / a) * (t1 n - t2 n) := by
        congr 1
        apply tsum_congr
        intro n
        unfold c
        field_simp [haxq0 n]
  -- W6: diagonal identity.
  have hdiag_eq : ∀ m : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, f p = s1 m - s2 m := by
    intro m
    cases m with
    | zero =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [f, c, t1, t2, s1, s2]
    | succ M =>
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ']
      have hzero : f (0, M + 1 - 0) = 0 := by
        rw [Nat.sub_zero]
        simp [f, c, t1, t2]
      rw [hzero, add_zero]
      have hsum_eq : (∑ k ∈ Finset.range (M + 1), f (k + 1, M + 1 - (k + 1)))
          = ∑ j ∈ Finset.range (M + 1), f (j + 1, M - j) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [show M + 1 - (k + 1) = M - k by omega]
      rw [hsum_eq]
      have hterm : ∀ j ∈ Finset.range (M + 1),
          f (j + 1, M - j) = (-1 : ℂ) ^ (M + 1) * a ^ (M + 1) *
            q ^ ((M + 1) * (M + 2) / 2) *
            (x ^ j * q ^ (j * (j + 1)) /
              (qPoch q q j * qPoch q q (M - j) * qPoch (x * q) q (j + 1))) := by
        intro j hj
        have hjle : j ≤ M := by simpa using Finset.mem_range.mp hj
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjle
        rw [Nat.add_sub_cancel_left]
        obtain ⟨A, hA⟩ : ∃ A, j * (j + 1) = 2 * A :=
          ⟨j * (j + 1) / 2, (Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)).symm⟩
        obtain ⟨T, hT⟩ : ∃ T, k * (k + 1) = 2 * T :=
          ⟨k * (k + 1) / 2, (Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)).symm⟩
        have hAz : ((j : ℤ) * (j + 1)) = 2 * A := by exact_mod_cast hA
        have hTz : ((k : ℤ) * (k + 1)) = 2 * T := by exact_mod_cast hT
        have two_pos' : (0 : ℕ) < 2 := by norm_num
        have h1 : (j + 1) * (3 * (j + 1) - 1) / 2 = 3 * A + j + 1 := by
          have h : (j + 1) * (3 * (j + 1) - 1) = 2 * (3 * A + j + 1) := by
            rw [show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
            zify
            linear_combination 3 * hAz
          rw [h, Nat.mul_div_cancel_left _ two_pos']
        have h2 : (j + 1) * (3 * (j + 1) + 1) / 2 = 3 * A + 2 * j + 2 := by
          have h : (j + 1) * (3 * (j + 1) + 1) = 2 * (3 * A + 2 * j + 2) := by
            zify
            linear_combination 3 * hAz
          rw [h, Nat.mul_div_cancel_left _ two_pos']
        have h3 : (j + k + 1) * (j + k + 2) / 2 = A + T + j * k + j + k + 1 := by
          have h : (j + k + 1) * (j + k + 2) = 2 * (A + T + j * k + j + k + 1) := by
            zify
            linear_combination hAz + hTz
          rw [h, Nat.mul_div_cancel_left _ two_pos']
        have hTd : k * (k + 1) / 2 = T := by
          rw [hT, Nat.mul_div_cancel_left _ two_pos']
        have hxne0 : x ≠ 0 := div_ne_zero ha hb
        have hba : b / a = x⁻¹ := by rw [show x = a / b from rfl, inv_div]
        have hbinv : b⁻¹ = x / a := by
          rw [show x = a / b from rfl, div_div_cancel_left' ha]
        have hq0j : qPoch q q j ≠ 0 := hq0 j
        have hq0k : qPoch q q k ≠ 0 := hq0 k
        have hxq0j1 : qPoch (x * q) q (j + 1) ≠ 0 := hxq0 (j + 1)
        have haxq0j1 : qPoch (a * q) q (j + 1) ≠ 0 := haxq0 (j + 1)
        have hqne : 1 - q * q ^ j ≠ 0 := by
          rw [← pow_succ']
          exact sub_ne_zero.mpr (hqpow_ne_one j).symm
        have hf : f (j + 1, k) =
            (b / a) * ((-1 : ℂ) ^ (j + 1) * a ^ (2 * (j + 1)) * (b⁻¹) ^ (j + 1) *
                q ^ ((j + 1) * (3 * (j + 1) - 1) / 2) /
                (qPoch q q (j + 1) * qPoch (a * q / b) q (j + 1) * qPoch (a * q) q (j + 1)) -
              (-1 : ℂ) ^ (j + 1) * a ^ (2 * (j + 1)) * (b⁻¹) ^ (j + 1) *
                q ^ ((j + 1) * (3 * (j + 1) + 1) / 2) /
                (qPoch q q (j + 1) * qPoch (a * q / b) q (j + 1) * qPoch (a * q) q (j + 1))) *
              qPoch (a * q) q (j + 1) *
            ((-1 : ℂ) ^ k * a ^ k * q ^ (k * (k + 1) / 2 + (j + 1) * k) / qPoch q q k) := rfl
        rw [hf, hx, hba, hbinv, h1, h2, hTd, qPoch_succ82 q q j, h3, hA]
        exact diag_term82 a x q (qPoch q q j) (qPoch q q k) (qPoch (x * q) q (j + 1))
          (qPoch (a * q) q (j + 1)) j k A T ha hxne0 hq0j hq0k hxq0j1 haxq0j1 hqne
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.mul_sum]
      have hcore := core_F82 q x M hq (fun k => habq k)
      rw [hcore]
      have hright : (-1 : ℂ) ^ (M + 1) * a ^ (M + 1) * q ^ ((M + 1) * (M + 2) / 2) *
          (1 / (qPoch q q M * qPoch (x * q) q (M + 1))) = s1 (M + 1) - s2 (M + 1) := by
        have hqne : 1 - q * q ^ M ≠ 0 := by
          rw [← pow_succ']
          exact sub_ne_zero.mpr (hqpow_ne_one M).symm
        have hE : (M + 1) * (M + 1 + 1) / 2 = (M + 1) * (M + 2) / 2 := by
          rw [show M + 1 + 1 = M + 2 by omega]
        show _ = (-1 : ℂ) ^ (M + 1) * a ^ (M + 1) * q ^ ((M + 1) * (M + 1 + 1) / 2) /
              (qPoch q q (M + 1) * qPoch (a * q / b) q (M + 1)) -
            (-1 : ℂ) ^ (M + 1) * a ^ (M + 1) * q ^ ((M + 1) * (M + 1 + 1) / 2 + (M + 1)) /
              (qPoch q q (M + 1) * qPoch (a * q / b) q (M + 1))
        rw [hE, hx, qPoch_succ82 q q M]
        exact diag_right82 _ _ q _ _ M _ (hq0 M) (hxq0 (M + 1)) hqne
      exact hright
  -- W7: assembly.
  have hdiag : ∑' p : ℕ × ℕ, f p =
      ∑' m : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, f p := by
    have hf_sigma : Summable
        (fun x : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) => f x.2) :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff (f := f)).mpr hf_summable
    calc ∑' p : ℕ × ℕ, f p
        = ∑' x : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n), f x.2 :=
          (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f).symm
      _ = ∑' n : ℕ, ∑' c : Finset.HasAntidiagonal.antidiagonal n, f c :=
          hf_sigma.tsum_sigma' (fun n => (hasSum_fintype _).summable)
      _ = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p := by
          refine tsum_congr (fun n => ?_)
          rw [tsum_fintype, Finset.sum_coe_sort]
  have hrows' : ∑' p : ℕ × ℕ, f p =
      qPochInf (a * q) q * ((b / a) * (∑' n : ℕ, t1 n - ∑' n : ℕ, t2 n)) := by
    rw [hrows, tsum_mul_left, ht1.tsum_sub ht2]
  have hmain : qPochInf (a * q) q * ((b / a) * (∑' n : ℕ, t1 n - ∑' n : ℕ, t2 n)) =
      ∑' n : ℕ, (s1 n - s2 n) := by
    rw [← hrows', hdiag]
    apply tsum_congr
    intro m
    exact hdiag_eq m
  have hfinal : (∑' n : ℕ, s1 n) / qPochInf (a * q) q - (∑' n : ℕ, s2 n) / qPochInf (a * q) q =
      (b / a) * (∑' n : ℕ, t1 n) - (b / a) * (∑' n : ℕ, t2 n) := by
    have hqInf_ne : qPochInf (a * q) q ≠ 0 := haqInf
    have hSsub : ∑' n : ℕ, (s1 n - s2 n) = (∑' n : ℕ, s1 n) - (∑' n : ℕ, s2 n) :=
      hs1.tsum_sub hs2
    rw [← sub_div, ← hSsub, ← hmain]
    field_simp [hqInf_ne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hs1
  · exact hs2
  · exact ht1
  · exact ht2
  · show (∑' n : ℕ, s1 n) / qPochInf (a * q) q - (∑' n : ℕ, s2 n) / qPochInf (a * q) q =
      (b / a) * (∑' n : ℕ, t1 n) - (b / a) * (∑' n : ℕ, t2 n)
    exact hfinal

