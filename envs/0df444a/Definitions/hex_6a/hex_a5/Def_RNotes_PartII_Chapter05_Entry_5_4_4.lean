-- Prove2me | Definitions.hex_6a.hex_a5.Def_RNotes_PartII_Chapter05_Entry_5_4_4
-- name    : RNotes_PartII_Chapter05_Entry_5_4_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:27:04.496455+00:00
-- url     : https://prove2.me/theorems/6aa5b4c9-d4fe-5e98-bfbc-e135ca2704dd
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_4
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_4 of the rnote repository at ff7e780a.

import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
import Definitions.hex_be.hex_2c.Def_RNotes_PartII_Chapter05_Entry_5_4_4_Fubini
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.4.4

For `a ≠ 0` and `‖q‖ < 1`,

  `(1 + 1/a) ∑_{n≥0} (aq;q²)_n (q/a;q²)_n / (-q;q)_{2n+1} · qⁿ`
  `= ∑_{n≥0} (-1)^n (aⁿ + a^{-n-1}) q^{n²+n}`

The proof uses (1.7.3) to expand `(aq;q²)_N (a⁻¹q;q²)_N` as a q-binomial
sum (5.4.8), then evaluates the inner sums via q-Pascal and the q-Gauss
summation (1.2.9).
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_4

open RNotes

noncomputable section

/-- The domain printed for Entry 5.4.4. -/
def sourceDomain (a q : ℂ) : Prop :=
  a ≠ 0 ∧ ‖q‖ < 1

/-- The summand on the left side of Entry 5.4.4. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) (q ^ 2) n *
    Upstream.finiteQPoch (q / a) (q ^ 2) n /
      Upstream.finiteQPoch (-q) q (2 * n + 1) *
    q ^ n

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The `n`-th term of the right-side series. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (a ^ n + (a⁻¹) ^ (n + 1)) * q ^ (n ^ 2 + n)

noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- Entry 5.4.4 as printed. -/
def statement (a q : ℂ) : Prop :=
  (1 + a⁻¹) * leftSeries a q = rightSeries a q

/-- Ordinary nonvanishing of every denominator displayed by the source. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  a ≠ 0 ∧ (∀ n : ℕ, Upstream.finiteQPoch (-q) q (2 * n + 1) ≠ 0)

/-! ## Summability -/

theorem leftTerm_summable (a q : ℂ) (h : sourceDomain a q) :
    Summable (leftTerm a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.2 (by norm_num)
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a * q) (q ^ 2) hq2
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (q / a) (q ^ 2) hq2
  have hden : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by simpa using h.2) h.2
  obtain ⟨Ci, hCi⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q h.2 hden
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hCi0 : 0 ≤ Ci := (norm_nonneg _).trans (hCi 0)
  let C : ℝ := Ca * Cb * Ci
  have hmajor : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) h.2).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
  have hab := mul_le_mul (hCa n) (hCb n) (norm_nonneg _) hCa0
  have habi := mul_le_mul hab (hCi (2 * n + 1)) (norm_nonneg _)
    (mul_nonneg hCa0 hCb0)
  calc
    ‖Upstream.finiteQPoch (a * q) (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch (q / a) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q) q (2 * n + 1))⁻¹‖ *
          ‖q‖ ^ n ≤
        (Ca * Cb * Ci) * ‖q‖ ^ n :=
      mul_le_mul_of_nonneg_right habi (pow_nonneg (norm_nonneg q) n)
    _ = C * ‖q‖ ^ n := by rfl

theorem rightTerm_summable (a q : ℂ) (h : sourceDomain a q) :
    Summable (rightTerm a q) := by
  let K : ℝ := max 1 (max ‖a‖ ‖a⁻¹‖)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    exact le_max_left _ _
  have hKa : ‖a‖ ≤ K := by
    dsimp [K]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hKai : ‖a⁻¹‖ ≤ K := by
    dsimp [K]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hmajor :
      Summable (fun n : ℕ => (2 * K) * (K ^ n * ‖q‖ ^ (n ^ 2))) := by
    simpa only [norm_pow] using
      (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
        K q hK0 h.2).mul_left (2 * K)
  have hKpow (n : ℕ) : K ^ n ≤ K ^ (n + 1) := by
    calc
      K ^ n = K ^ n * 1 := by ring
      _ ≤ K ^ n * K :=
        mul_le_mul_of_nonneg_left hK1 (pow_nonneg hK0 n)
      _ = K ^ (n + 1) := by rw [pow_succ]
  have hsum (n : ℕ) :
      ‖a ^ n + (a⁻¹) ^ (n + 1)‖ ≤ 2 * K ^ (n + 1) := by
    calc
      ‖a ^ n + (a⁻¹) ^ (n + 1)‖ ≤
          ‖a‖ ^ n + ‖a⁻¹‖ ^ (n + 1) := by
        simpa only [norm_pow] using
          (norm_add_le (a ^ n) ((a⁻¹) ^ (n + 1)))
      _ ≤ K ^ n + K ^ (n + 1) := add_le_add
        (pow_le_pow_left₀ (norm_nonneg a) hKa n)
        (pow_le_pow_left₀ (norm_nonneg a⁻¹) hKai (n + 1))
      _ ≤ K ^ (n + 1) + K ^ (n + 1) :=
        add_le_add (hKpow n) (le_refl _)
      _ = 2 * K ^ (n + 1) := by ring
  have hqpow (n : ℕ) :
      ‖q‖ ^ (n ^ 2 + n) ≤ ‖q‖ ^ (n ^ 2) := by
    rw [pow_add]
    exact mul_le_of_le_one_right
      (pow_nonneg (norm_nonneg q) (n ^ 2))
      (pow_le_one₀ (norm_nonneg q) h.2.le)
  apply hmajor.of_norm_bounded
  intro n
  simp only [rightTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  calc
    1 * ‖a ^ n + (a⁻¹) ^ (n + 1)‖ * ‖q‖ ^ (n ^ 2 + n) ≤
        (2 * K ^ (n + 1)) * ‖q‖ ^ (n ^ 2 + n) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (hsum n)
          (pow_nonneg (norm_nonneg q) (n ^ 2 + n)))
    _ ≤ (2 * K ^ (n + 1)) * ‖q‖ ^ (n ^ 2) := by
      exact mul_le_mul_of_nonneg_left (hqpow n)
        (mul_nonneg (by norm_num) (pow_nonneg hK0 (n + 1)))
    _ = (2 * K) * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
      rw [pow_succ]
      ring

/-! ## Denominator admissibility -/

theorem sourceDomain_denominatorAdmissible
    (a q : ℂ) (h : sourceDomain a q) : DenominatorAdmissible a q := by
  refine ⟨h.1, fun n => ?_⟩
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) q (by simpa using h.2) h.2 (2 * n + 1)

/-! ## Parameter inversion -/

/-- The left summand is invariant under the source involution `a ↦ a⁻¹`. -/
theorem leftTerm_inv (a q : ℂ) (n : ℕ) :
    leftTerm a⁻¹ q n = leftTerm a q n := by
  have h₁ : a⁻¹ * q = q / a := by
    simp [div_eq_mul_inv, mul_comm]
  have h₂ : q / a⁻¹ = a * q := by
    simp [div_eq_mul_inv, mul_comm]
  rw [leftTerm, leftTerm, h₁, h₂]
  ring

/-- The full left series inherits parameter inversion term by term. -/
theorem leftSeries_inv (a q : ℂ) :
    leftSeries a⁻¹ q = leftSeries a q := by
  unfold leftSeries
  exact tsum_congr (leftTerm_inv a q)

/-! ## Main identity -/

theorem identity_of_ne_zero
    (a q : ℂ) (h : sourceDomain a q) (_hq0 : q ≠ 0) :
    statement a q := by
  let row (b : ℂ) (N : ℕ) : ℂ :=
    adjacentLaurentSum b q N * q ^ N /
      Upstream.finiteQPoch (-q) q (2 * N + 1)
  have hleft (N : ℕ) :
      leftTerm a q N = finiteNumerator a q N * q ^ N /
        Upstream.finiteQPoch (-q) q (2 * N + 1) := by
    unfold leftTerm finiteNumerator
    ring
  have hrow (N : ℕ) :
      (1 + a⁻¹) * leftTerm a q N = row a N + a⁻¹ * row a⁻¹ N := by
    rw [hleft]
    calc
      (1 + a⁻¹) *
          (finiteNumerator a q N * q ^ N /
            Upstream.finiteQPoch (-q) q (2 * N + 1)) =
          (adjacentLaurentSum a q N +
              a⁻¹ * adjacentLaurentSum a⁻¹ q N) * q ^ N /
            Upstream.finiteQPoch (-q) q (2 * N + 1) :=
        equation_5_4_9_fixedOuter a q N h.1
      _ = row a N + a⁻¹ * row a⁻¹ N := by
        dsimp [row]
        ring
  have hrowA : Summable (row a) := by
    simpa only [row] using positiveLaurentRow_summable a q h.2
  have hrowInv : Summable (row a⁻¹) := by
    simpa only [row] using positiveLaurentRow_summable a⁻¹ q h.2
  have hpositiveA := positiveQuadraticTerm_summable a q h.2
  have hpositiveInv := positiveQuadraticTerm_summable a⁻¹ q h.2
  rw [statement, leftSeries, rightSeries, ← tsum_mul_left]
  calc
    (∑' N : ℕ, (1 + a⁻¹) * leftTerm a q N) =
        ∑' N : ℕ, (row a N + a⁻¹ * row a⁻¹ N) := by
      apply tsum_congr
      exact hrow
    _ = (∑' N : ℕ, row a N) + ∑' N : ℕ, a⁻¹ * row a⁻¹ N :=
      hrowA.tsum_add (hrowInv.mul_left a⁻¹)
    _ = (∑' N : ℕ, row a N) + a⁻¹ * ∑' N : ℕ, row a⁻¹ N := by
      rw [tsum_mul_left]
    _ = (∑' j : ℕ, (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j)) +
        a⁻¹ * ∑' j : ℕ,
          (-1 : ℂ) ^ j * (a⁻¹) ^ j * q ^ (j ^ 2 + j) := by
      rw [show (∑' N : ℕ, row a N) =
          ∑' j : ℕ, (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j) by
            simpa only [row] using positiveLaurentSeries_eq a q h.2,
        show (∑' N : ℕ, row a⁻¹ N) =
          ∑' j : ℕ, (-1 : ℂ) ^ j * (a⁻¹) ^ j * q ^ (j ^ 2 + j) by
            simpa only [row] using positiveLaurentSeries_eq a⁻¹ q h.2]
    _ = ∑' j : ℕ,
        ((-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j) +
          a⁻¹ * ((-1 : ℂ) ^ j * (a⁻¹) ^ j * q ^ (j ^ 2 + j))) := by
      rw [← tsum_mul_left]
      exact (hpositiveA.tsum_add (hpositiveInv.mul_left a⁻¹)).symm
    _ = ∑' j : ℕ, rightTerm a q j := by
      apply tsum_congr
      intro j
      unfold rightTerm
      rw [pow_succ]
      ring

theorem identity_zero (a : ℂ) (_ha : a ≠ 0) :
    statement a 0 := by
  have hleft : leftSeries a 0 = 1 := by
    rw [leftSeries, tsum_eq_single 0]
    · simp [leftTerm, Upstream.finiteQPoch]
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [leftTerm, Upstream.finiteQPoch]
  have hright : rightSeries a 0 = 1 + a⁻¹ := by
    rw [rightSeries, tsum_eq_single 0]
    · simp [rightTerm]
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [rightTerm]
  rw [statement, hleft, hright]
  simp

/-- Faithful formalization of Part II, Entry 5.4.4. -/
theorem identity
    (a q : ℂ) (h : sourceDomain a q) :
    statement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero a h.1
  · exact identity_of_ne_zero a q h hq0

end

end RNotes.PartII.Chapter05.Entry_5_4_4


