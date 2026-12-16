-- Prove2me | Definitions.hex_9b.hex_f2.Def_RNotes_PartII_Chapter01_Entry_1_4_5
-- name    : RNotes_PartII_Chapter01_Entry_1_4_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:50:51.789261+00:00
-- url     : https://prove2.me/theorems/9bf2f2be-2b18-50c4-a936-aa30741261f4
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_5
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_5 of the rnote repository at ff7e780a.

import Definitions.hex_e1.hex_67.Def_RNotes_PartII_Chapter01_Entry_1_4_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 1.4.5

The book labels this formula as a corrected version of Ramanujan's claim.  Its
proof specializes Theorem 1.2.1 at `h = 2`, `A = 0`, `B = q`,
`C = -a*q²`, and `t = q²`.

The printed phrase "for any complex number `a`" does not exclude zeros in
`(-a*q;q)_{2n+1}`.  The formal statement therefore exposes finite
denominator admissibility and proves a concrete failure of the printed
domain.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_5

open RNotes
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/--
The finite denominator condition required by the right-hand summands.  Using
all prefixes is equivalent to excluding every zero factor and also supplies
the shifted denominator needed by Heine's transformation.
-/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  Heine.DenominatorAdmissible (-a * q) q

/-- The summand on the left side of corrected Entry 1.4.5. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-a * q) q n *
    RNotes.Upstream.finiteQPoch (-q) q n * q ^ n

/-- The series on the left side of corrected Entry 1.4.5. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The summand in the product-multiplied series on the right. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch q (q ^ 2) n * q ^ (2 * n) /
    RNotes.Upstream.finiteQPoch (-a * q) q (2 * n + 1)

/-- The series multiplied by the two infinite products on the right. -/
noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- The corrected source identity on its explicit analytic domain. -/
noncomputable def statement (a q : ℂ) : Prop :=
  leftSeries a q =
    qPochhammerInfinity (-q) q *
      qPochhammerInfinity (-a * q) q * rightSeries a q

/-! ## Finite product algebra and the Heine substitution -/

/--
Splitting off the initial factor identifies the printed odd-length
denominator with Heine's shifted even-length denominator.
-/
theorem finite_neg_aq_succ_split (a q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-a * q) q (2 * n + 1) =
      (1 + a * q) *
        RNotes.Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) := by
  simpa using
    Entry_1_4_1.finite_neg_bq_succ_split a q n

/-- The squared Heine parameter remains in the open unit disk. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/--
The source denominator condition supplies both denominator families required
by the specialized Heine transformation.
-/
theorem heineDenominatorAdmissible (a q : ℂ)
    (hden : DenominatorAdmissible a q) :
    Heine.DenominatorAdmissible (-a * q ^ 2) q ∧
      Heine.DenominatorAdmissible (0 * q ^ 2) (q ^ 2) := by
  constructor
  · first | exact finiteQPoch_shift_ne_zero (-a * q) q hden | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-a * q) q hden; simp [pow_two, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-a * q) q hden; simp [pow_two, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [pow_two, mul_assoc] using finiteQPoch_shift_ne_zero (-a * q) q hden
  · intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/--
The specialized left Heine summand is the source-right summand multiplied by
the missing initial factor `1+a*q`.
-/
theorem heine_leftTerm_eq_factor_rightTerm (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q)
    (n : ℕ) :
    Heine.leftTerm 0 q (-a * q ^ 2) q (q ^ 2) n =
      (1 + a * q) * rightTerm a q n := by
  have hq2 := norm_q_sq_lt_one q hq
  have hshifted :=
    (heineDenominatorAdmissible a q hden).1 (2 * n)
  have hsourceFinite := hden (2 * n + 1)
  have hshifted' :
      RNotes.Upstream.finiteQPoch (-(q ^ 2 * a)) q (2 * n) ≠ 0 := by
    simpa [mul_comm] using hshifted
  have hsourceFinite' :
      RNotes.Upstream.finiteQPoch (-(q * a)) q (2 * n + 1) ≠ 0 := by
    simpa [mul_comm] using hsourceFinite
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hsplit := finite_neg_aq_succ_split a q n
  have hsplit' :
      RNotes.Upstream.finiteQPoch (-(q * a)) q (2 * n + 1) =
        (1 + q * a) *
          RNotes.Upstream.finiteQPoch (-(q ^ 2 * a)) q (2 * n) := by
    simpa [mul_comm] using hsplit
  have heven := Entry_1_4_2.finite_euler_even_odd q n
  have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by
    rw [← pow_mul]
  unfold Heine.leftTerm rightTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [one_mul]
  field_simp
    [hshifted, hsourceFinite, hshifted', hsourceFinite', hEuler]
  rw [hsplit', heven, hpow]
  ring

/--
Away from `q=0`, the transformed Heine summand is exactly the source-left
summand.  The identity uses
`(q;q)_n(-q;q)_n=(q²;q²)_n`.
-/
theorem heine_rightTerm_eq_leftTerm (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) (n : ℕ) :
    Heine.rightTerm 0 q (-a * q ^ 2) q (q ^ 2) n =
      leftTerm a q n := by
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hratio : (-a * q ^ 2) / q = -a * q := by
    field_simp [hq0]
  have hmulneg := Entry_1_4_2.finite_euler_mul_neg q n
  unfold Heine.rightTerm leftTerm
  rw [hratio, show 0 * q ^ 2 = 0 by ring,
    Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  field_simp [hEuler]
  rw [← hmulneg]
  ring

/--
Whole-series form of the left termwise specialization, including the shifted
initial factor.
-/
theorem heine_leftSeries_eq_factor_rightSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    Heine.leftSeries 0 q (-a * q ^ 2) q (q ^ 2) =
      (1 + a * q) * rightSeries a q := by
  rw [Heine.leftSeries, rightSeries, ← tsum_mul_left]
  apply tsum_congr
  exact heine_leftTerm_eq_factor_rightTerm a q hq hden

/-- Whole-series form of the transformed termwise specialization. -/
theorem heine_rightSeries_eq_leftSeries (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Heine.rightSeries 0 q (-a * q ^ 2) q (q ^ 2) =
      leftSeries a q := by
  apply tsum_congr
  exact heine_rightTerm_eq_leftTerm a q hq hq0

/-! ## Convergence and the zero-base endpoint -/

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index right summand vanishes at `q=0`. -/
theorem rightTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    rightTerm a 0 (n + 1) = 0 := by
  have hpos : 2 * (n + 1) ≠ 0 := by omega
  simp [rightTerm, hpos]

/-- The source-left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n

/-- The source-right series has value one at zero base. -/
@[simp] theorem rightSeries_q_zero (a : ℂ) :
    rightSeries a 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact rightTerm_q_zero_succ a n

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (a q : ℂ)
    (hq : chapterDomain q) :
    Summable (leftTerm a q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact leftTerm_q_zero_succ a n
  · have hzeroDen :
        Heine.DenominatorAdmissible (0 * q ^ 2) (q ^ 2) := by
      intro n
      simp [Entry_1_3_2.finiteQPoch_zero_parameter]
    have hHeine :=
      Heine.rightSeries_summable
        0 q (-a * q ^ 2) q (q ^ 2)
        hq hq (norm_q_sq_lt_one q hq) hzeroDen
    exact hHeine.congr
      (heine_rightTerm_eq_leftTerm a q hq hq0)

/-- The source-right series is absolutely summable on the explicit domain. -/
theorem rightSeries_summable (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    Summable (rightTerm a q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact rightTerm_q_zero_succ a n
  · have hHeine :=
      Heine.leftSeries_summable
        0 q (-a * q ^ 2) q (q ^ 2)
        hq hq hq0 (norm_q_sq_lt_one q hq)
        (heineDenominatorAdmissible a q hden).1
    have hfactor : 1 + a * q ≠ 0 := by
      intro hzero
      apply hden 1
      simp [RNotes.Upstream.finiteQPoch, hzero]
    have hscaled :
        Summable (fun n : ℕ => (1 + a * q) * rightTerm a q n) := by
      apply hHeine.congr
      exact heine_leftTerm_eq_factor_rightTerm a q hq hden
    exact (summable_mul_left_iff hfactor).mp hscaled

/-! ## Product algebra and capstone theorems -/

/-- The product `(-a*q;q)_∞` splits off its initial factor. -/
theorem qPochhammerInfinity_neg_aq_one_step (a q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (-a * q) q =
      (1 + a * q) * qPochhammerInfinity (-a * q ^ 2) q :=
  Entry_1_4_1.qPochhammerInfinity_neg_bq_one_step a q hq

/--
The printed chapter domain does not ensure that the displayed summands are
defined.  At `a=-2` and `q=1/2`, the first denominator factor vanishes.
-/
theorem chapterDomain_not_denominatorAdmissible :
    ∃ a q : ℂ,
      chapterDomain q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨-2, 1 / 2, ?_, ?_⟩
  · norm_num [chapterDomain]
  · intro hden
    have h := hden 1
    norm_num [RNotes.Upstream.finiteQPoch] at h

/--
The two termwise series identifications certify the exact specialization of
Theorem 1.2.1 used by the book.
-/
theorem relationToHeine (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q)
    (hq0 : q ≠ 0) :
    Heine.leftSeries 0 q (-a * q ^ 2) q (q ^ 2) =
        (1 + a * q) * rightSeries a q ∧
      Heine.rightSeries 0 q (-a * q ^ 2) q (q ^ 2) =
        leftSeries a q :=
  ⟨heine_leftSeries_eq_factor_rightSeries a q hq hden,
    heine_rightSeries_eq_leftSeries a q hq hq0⟩

/--
Corrected Entry 1.4.5 on the explicit analytic domain.  The nonzero-base case
is Heine's transformation followed by two product identities; `q=0` is
evaluated directly.
-/
theorem identity (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    statement a q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, qPochhammerInfinity, qPochhammerFactor]
  · have htransform :=
      Heine.transformation_crossMultiplied
        0 q (-a * q ^ 2) q (q ^ 2)
        hq hq hq0 (norm_q_sq_lt_one q hq)
        (heineDenominatorAdmissible a q hden).1
        (heineDenominatorAdmissible a q hden).2
    rw [heine_leftSeries_eq_factor_rightSeries a q hq hden,
      heine_rightSeries_eq_leftSeries a q hq hq0]
      at htransform
    have hzeroProduct : qPochhammerInfinity (0 * q ^ 2) (q ^ 2) = 1 := by
      simp [qPochhammerInfinity, qPochhammerFactor]
    rw [hzeroProduct, mul_one] at htransform
    have hnegA :=
      qPochhammerInfinity_neg_aq_one_step a q hq
    have hmulneg :=
      qPochhammerInfinity_mul_neg q q hq
    have hqInf :
        qPochhammerInfinity q q ≠ 0 :=
      eulerPochhammerInfinity_ne_zero q hq
    rw [statement]
    apply mul_left_cancel₀ hqInf
    calc
      qPochhammerInfinity q q * leftSeries a q =
          qPochhammerInfinity (-a * q ^ 2) q *
            qPochhammerInfinity (q ^ 2) (q ^ 2) *
            ((1 + a * q) * rightSeries a q) :=
        htransform.symm
      _ = qPochhammerInfinity q q *
          (qPochhammerInfinity (-q) q *
            qPochhammerInfinity (-a * q) q * rightSeries a q) := by
        rw [hnegA]
        calc
          qPochhammerInfinity (-a * q ^ 2) q *
                qPochhammerInfinity (q ^ 2) (q ^ 2) *
                ((1 + a * q) * rightSeries a q) =
              qPochhammerInfinity (q ^ 2) (q ^ 2) *
                ((1 + a * q) *
                  qPochhammerInfinity (-a * q ^ 2) q *
                  rightSeries a q) := by ring
          _ = (qPochhammerInfinity q q *
                qPochhammerInfinity (-q) q) *
                ((1 + a * q) *
                  qPochhammerInfinity (-a * q ^ 2) q *
                  rightSeries a q) := by rw [hmulneg]
          _ = qPochhammerInfinity q q *
                (qPochhammerInfinity (-q) q *
                  ((1 + a * q) *
                    qPochhammerInfinity (-a * q ^ 2) q) *
                  rightSeries a q) := by ring

end RNotes.PartII.Chapter01.Entry_1_4_5


