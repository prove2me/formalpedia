-- Prove2me | Definitions.hex_b3.hex_13.Def_RNotes_PartII_Chapter04_Entry_4_3_4_Analytic
-- name    : RNotes_PartII_Chapter04_Entry_4_3_4_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:12:01.36773+00:00
-- url     : https://prove2.me/theorems/b313753d-693c-5056-b748-21d2b6389220
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_4_Analytic
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_4_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_4_Analytic of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.4: source domain and convergence

Andrews--Berndt, Part II, Entry 4.3.4, printed page 90 (one-based PDF
page 98, notebook page 3), states the identity under the Chapter 4 condition
`‖q‖ < 1` and the additional bound `‖a*q‖ < 1`.  Unlike the preceding
entries, that bound already excludes every zero of the printed finite
denominator.  This file records that fact and the absolute convergence of
both displayed series, independently of the Bailey specialization used to
prove their equality.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_4

open RNotes
open scoped Topology

/-- The Chapter 4 disk together with the local bound printed for Entry 4.3.4. -/
def sourceDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a * q‖ < 1

/-- The summand on the left of Entry 4.3.4. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n *
      Upstream.finiteQPoch (a * q) (q ^ 2) n *
      a ^ n * q ^ n /
    Upstream.finiteQPoch (-a * q) q (2 * n + 1)

/-- The left series printed in Entry 4.3.4. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The partial-theta summand on the right of Entry 4.3.4. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))

/-- The right series printed in Entry 4.3.4. -/
noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- Entry 4.3.4 exactly as printed. -/
noncomputable def statement (a q : ℂ) : Prop :=
  leftSeries a q = rightSeries a q

/-- Squaring the base preserves the chapter disk. -/
theorem norm_q_sq_lt_one (a q : ℂ) (hsource : sourceDomain a q) :
    ‖q ^ 2‖ < 1 :=
  Chapter01.Entry_1_6_4.norm_q_sq_lt_one a q hsource

/-- The printed local bound excludes the apparent linear divisor `1+a*q`. -/
theorem one_add_aq_ne_zero (a q : ℂ) (hsource : sourceDomain a q) :
    1 + a * q ≠ 0 := by
  intro hzero
  have haq : a * q = -1 := by linear_combination hzero
  have hnorm : ‖a * q‖ = 1 := by rw [haq]; norm_num
  exact (ne_of_lt hsource.2) hnorm

/-- Every finite denominator in the printed left series is nonzero. -/
theorem denominatorAdmissible (a q : ℂ) (hsource : sourceDomain a q)
    (n : ℕ) :
    Upstream.finiteQPoch (-a * q) q (2 * n + 1) ≠ 0 := by
  apply Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · simpa [norm_mul] using hsource.2
  · exact hsource.1

/-- The odd printed denominator splits into its initial factor and the
remaining even prefix. -/
theorem denominator_split (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (-a * q) q (2 * n + 1) =
      (1 + a * q) * Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) := by
  have h := finiteQPoch_succ_head (-a * q) q (2 * n)
  convert h using 1 <;> (try rfl) <;> ring

/-- Finite `(q;q²)` prefixes are uniformly bounded. -/
theorem exists_qFinite_norm_bound (a q : ℂ)
    (hsource : sourceDomain a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖Upstream.finiteQPoch q (q ^ 2) n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q (q ^ 2) (norm_q_sq_lt_one a q hsource)
  refine ⟨C, ?_, hC⟩
  exact (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC 0)

/-- Finite `(a*q;q²)` prefixes are uniformly bounded. -/
theorem exists_aqFinite_norm_bound (a q : ℂ)
    (hsource : sourceDomain a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖Upstream.finiteQPoch (a * q) (q ^ 2) n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a * q) (q ^ 2) (norm_q_sq_lt_one a q hsource)
  refine ⟨C, ?_, hC⟩
  exact (norm_nonneg
    (Upstream.finiteQPoch (a * q) (q ^ 2) 0)).trans (hC 0)

/-- Reciprocals of the printed denominator prefixes are uniformly bounded. -/
theorem exists_denominator_inv_norm_bound (a q : ℂ)
    (hsource : sourceDomain a q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(Upstream.finiteQPoch (-a * q) q (2 * n + 1))⁻¹‖ ≤ C := by
  have hinf : qPochhammerInfinity (-a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-a * q) q (by simpa [norm_mul] using hsource.2) hsource.1
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-a * q) q hsource.1 hinf
  refine ⟨C, ?_, fun n => hC (2 * n + 1)⟩
  exact (norm_nonneg
    (Upstream.finiteQPoch (-a * q) q 1)⁻¹).trans (hC 1)

/-- The printed left series is absolutely summable on its source domain. -/
theorem leftTerm_summable (a q : ℂ) (hsource : sourceDomain a q) :
    Summable (leftTerm a q) := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_qFinite_norm_bound a q hsource
  obtain ⟨Ca, hCa0, hCa⟩ := exists_aqFinite_norm_bound a q hsource
  obtain ⟨Cd, hCd0, hCd⟩ :=
    exists_denominator_inv_norm_bound a q hsource
  have hmajor : Summable (fun n : ℕ =>
      (Cq * Ca * Cd) * ‖a * q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q)) hsource.2).mul_left
      (Cq * Ca * Cd)
  apply hmajor.of_norm_bounded
  intro n
  rw [leftTerm, div_eq_mul_inv]
  simp only [norm_mul, norm_pow]
  have hpower : ‖a‖ ^ n * ‖q‖ ^ n = ‖a * q‖ ^ n := by
    rw [norm_mul, mul_pow]
  calc
    ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch (a * q) (q ^ 2) n‖ *
          ‖a‖ ^ n * ‖q‖ ^ n *
          ‖(Upstream.finiteQPoch (-a * q) q (2 * n + 1))⁻¹‖ =
        (‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch (a * q) (q ^ 2) n‖) *
          (‖a‖ ^ n * ‖q‖ ^ n) *
          ‖(Upstream.finiteQPoch (-a * q) q (2 * n + 1))⁻¹‖ := by ring
    _ =
        ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch (a * q) (q ^ 2) n‖ *
          ‖a * q‖ ^ n *
          ‖(Upstream.finiteQPoch (-a * q) q (2 * n + 1))⁻¹‖ := by
      rw [hpower]
    _ ≤
        Cq * Ca * ‖a * q‖ ^ n * Cd := by
      gcongr
      · exact hCq n
      · exact hCa n
      · exact hCd n
    _ = (Cq * Ca * Cd) * (‖a‖ * ‖q‖) ^ n := by
      rw [← norm_mul]
      ring

/-- The right summand is a standard unilateral theta term at base `q²`. -/
theorem rightTerm_eq_thetaNatTerm (a q : ℂ) (n : ℕ) :
    rightTerm a q n = thetaNatTerm (-a * q ^ 2) (q ^ 2) n := by
  have hexp :
      2 * n + 2 * Nat.choose n 2 = n * (n + 1) := by
    calc
      2 * n + 2 * Nat.choose n 2 =
          2 * (Nat.choose n 2 + n) := by ring
      _ = 2 * RNotesQseries.triangular n := by
        rw [← RNotes.forward_triangular_eq_choose_add]
        rfl
      _ = n * (n + 1) := RNotesQseries.two_mul_triangular n
  unfold rightTerm thetaNatTerm
  calc
    (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1)) =
        (-1 : ℂ) ^ n * a ^ n *
          q ^ (2 * n + 2 * Nat.choose n 2) := by rw [hexp]
    _ = (-a * q ^ 2) ^ n * (q ^ 2) ^ Nat.choose n 2 := by
      rw [pow_add, pow_mul, pow_mul, mul_pow, neg_pow]
      ring

/-- The printed partial-theta series is absolutely summable on the chapter disk. -/
theorem rightTerm_summable (a q : ℂ) (hsource : sourceDomain a q) :
    Summable (rightTerm a q) :=
  (summable_thetaNatTerm (-a * q ^ 2) (q ^ 2)
    (norm_q_sq_lt_one a q hsource)).congr
      (fun n => (rightTerm_eq_thetaNatTerm a q n).symm)

end RNotes.PartII.Chapter04.Entry_4_3_4


