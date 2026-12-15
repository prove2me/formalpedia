-- Prove2me | Definitions.hex_c5.hex_fc.Def_RNotes_PartII_Chapter02_Entry_2_2_2
-- name    : RNotes_PartII_Chapter02_Entry_2_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:31:12.046423+00:00
-- url     : https://prove2.me/theorems/c5fc8fa4-4c1e-572d-a559-37aee53d88e6
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_2_2
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_2_2 of the rnote repository at acdddf1a.

import Definitions.hex_d1.hex_ea.Def_RNotes_PartII_Chapter02_LimitingSearsThomae
import Definitions.hex_08.hex_e2.Def_RNotes_PartII_Chapter02_Entry_2_2_1
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 2.2.2

Entry 2.2.2, notebook page 8, printed page 46, and one-based Chapter 2 PDF
page 2, states under the chapter convention `|q|<1` that

```text
  sum n>=0 (-q^2;q^2)_n q^(n+1) / (q;q^2)_(n+1)
    =
  sum n>=0 (-q;q^2)_n q^((n+1)^2) / (q;q^2)_(n+1)^2.
```

The chapter hypothesis is sufficient: every finite denominator has parameter
`q` at base `q^2`, hence is nonzero.  The proof follows the source's exact
specialization of the limiting Sears--Thomae transformation (2.1.3), now
made rigorous in `LimitingSearsThomae`.  We set

```text
  (Q,A,B,D,E) = (q^2,q^2,-q,q^3,q^3).
```

The transformed series becomes the printed left series after one initial
factor is split from `(q;q^2)_(n+1)`.  The signed quadratic series becomes
the printed right series after the same split is used twice.  The endpoint
`q=0` is evaluated directly rather than being forced through reciprocal
parameters in the limiting proof.
-/

namespace RNotes.PartII.Chapter02.Entry_2_2_2

open RNotes
open SearsThomae
open LimitingSearsThomae

/-! ## Source statement and analytic domain -/

/-- The only hypothesis printed for Chapter 2 is that the base lies in the
open unit disk. -/
def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- The left summand exactly as printed in Entry 2.2.2. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n + 1) /
    RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1)

/-- The left series of Entry 2.2.2. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The right summand exactly as printed; the finite denominator is squared,
not evaluated at length `2(n+1)`. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ ((n + 1) ^ 2) /
    (RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1)) ^ 2

/-- The right series of Entry 2.2.2. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- The literal analytic statement of the entry. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = rightSeries q

/-! ## Consequences of the chapter domain -/

/-- Squaring the base preserves the open-unit-disk condition. -/
theorem squaredBaseDomain (q : ℂ) (hq : chapterDomain q) :
    BaseDomain (q ^ 2) := by
  rw [BaseDomain, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- The displayed denominator family `(q;q^2)_n` is regular everywhere on
the chapter disk. -/
theorem q_admissible (q : ℂ) (hq : chapterDomain q) :
    DenominatorAdmissible q (q ^ 2) := by
  intro n
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq (squaredBaseDomain q hq) n

/-- The lower Sears parameter `q^3` is also automatically regular. -/
theorem qCubed_admissible (q : ℂ) (hq : chapterDomain q) :
    DenominatorAdmissible (q ^ 3) (q ^ 2) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  intro n
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ 3) (q ^ 2) hq3 (squaredBaseDomain q hq) n

/-- Splitting the first factor is the only finite-product normalization
needed to pass from (2.1.3) to the notebook notation. -/
theorem finitePoch_q_succ (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) =
      (1 - q) * RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  convert Entry_2_2_1.finitePochhammer_succ_eq_initial_mul_shift
    q (q ^ 2) n using 1 <;> (try rfl)
  ring_nf

/-- Twice the backward-triangular exponent, together with the remaining
linear powers, is the square `(n+1)^2`. -/
theorem sourceExponent (n : ℕ) :
    2 * Nat.choose n 2 + 3 * n + 1 = (n + 1) ^ 2 := by
  calc
    2 * Nat.choose n 2 + 3 * n + 1 =
        (2 * Nat.choose n 2 + n) + 2 * n + 1 := by omega
    _ = n ^ 2 + 2 * n + 1 := by
      rw [Chapter01.Entry_1_7_6.two_choose_add_eq_sq]
    _ = (n + 1) ^ 2 := by ring

/-! ## Exact specialization of (2.1.3) -/

/-- At nonzero base, the denominator-cleared limiting Sears--Thomae theorem
specializes to the finite-factor relation used by the source. -/
theorem limitingSpecialization (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    limitingLeft (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) =
      (1 - q) *
        limitingRight (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) := by
  have hQ := squaredBaseDomain q hq
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hD0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hEA : (q ^ 3) / (q ^ 2) = q := by field_simp [hq0]
  have hlim := limitingSearsThomae_crossMultiplied
    (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) hQ hQ0 hQ0
      (neg_ne_zero.mpr hq0) hD0 hD0 hQ (by first | exact hq | (have hsimpa_aux := hq; simp [hEA, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [hEA, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta hEA; simpa [hEA, chapterDomain] using hq) | (delta chapterDomain; simpa [hEA, chapterDomain] using hq) | simpa [hEA, chapterDomain] using hq )
      (qCubed_admissible q hq) (qCubed_admissible q hq)
  rw [hEA] at hlim
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hQ 1
  have hsplit' :
      qPochhammerInfinity q (q ^ 2) =
        (1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2) := by
    rw [show q * (q ^ 2) ^ 1 = q ^ 3 by ring] at hsplit
    simpa [RNotes.Upstream.finiteQPoch] using hsplit
  rw [hsplit'] at hlim
  have hproduct : qPochhammerInfinity (q ^ 3) (q ^ 2) ≠ 0 :=
    infinitePochhammer_ne_zero (q ^ 3) (q ^ 2) hQ
      (qCubed_admissible q hq)
  apply mul_left_cancel₀ hproduct
  calc
    qPochhammerInfinity (q ^ 3) (q ^ 2) *
          limitingLeft (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) =
        qPochhammerInfinity (q ^ 3) (q ^ 2) * (1 - q) *
          limitingRight (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hlim
    _ = qPochhammerInfinity (q ^ 3) (q ^ 2) *
        ((1 - q) * limitingRight (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2)) := by
      ring

/-! ## Termwise normalization to the printed sums -/

/-- The transformed series in (2.1.3), multiplied by `q/(1-q)`, is the
printed left series term by term. -/
theorem scaledLimitingRightTerm_eq_leftTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    q / (1 - q) *
        limitingRightTerm (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) n =
      leftTerm q n := by
  have hOneQ : 1 - q ≠ 0 := by
    intro hzero
    have hqone : q = 1 := (sub_eq_zero.mp hzero).symm
    rw [hqone] at hq
    norm_num [chapterDomain] at hq
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2)
    (squaredBaseDomain q hq) n
  have hq3 := qCubed_admissible q hq n
  have hDB : (q ^ 3) / (-q) = -(q ^ 2) := by field_simp [hq0]
  have hEA : (q ^ 3) / (q ^ 2) = q := by field_simp [hq0]
  rw [limitingRightTerm, leftTerm, hDB, hEA, finitePoch_q_succ]
  field_simp [hOneQ, hEuler, hq3]
  ring

/-- The signed quadratic series in (2.1.3), multiplied by
`q/(1-q)^2`, is the printed right series term by term. -/
theorem scaledLimitingLeftTerm_eq_rightTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    q / (1 - q) ^ 2 *
        limitingLeftTerm (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) n =
      rightTerm q n := by
  have hOneQ : 1 - q ≠ 0 := by
    intro hzero
    have hqone : q = 1 := (sub_eq_zero.mp hzero).symm
    rw [hqone] at hq
    norm_num [chapterDomain] at hq
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2)
    (squaredBaseDomain q hq) n
  have hq3 := qCubed_admissible q hq n
  have hratio :
      q ^ 3 * q ^ 3 / (q ^ 2 * (-q)) = -(q ^ 3) := by
    field_simp [hq0]
  have hsign :
      (-1 : ℂ) ^ n * (-(q ^ 3)) ^ n = q ^ (3 * n) := by
    have hneg : (-(q ^ 3)) ^ n = (-1 : ℂ) ^ n * (q ^ 3) ^ n :=
      neg_pow (q ^ 3) n
    rw [hneg, ← mul_assoc, ← mul_pow]
    norm_num
    rw [← pow_mul]
  have hpower :
      q * (q ^ (3 * n) * (q ^ 2) ^ Nat.choose n 2) =
        q ^ ((n + 1) ^ 2) := by
    rw [← pow_mul, ← pow_add]
    rw [show q * q ^ (3 * n + 2 * Nat.choose n 2) =
      q ^ (3 * n + 2 * Nat.choose n 2) * q by ring, ← pow_succ]
    have hexponent := sourceExponent n
    congr 1
    omega
  rw [limitingLeftTerm, rightTerm, hratio, finitePoch_q_succ]
  field_simp [hOneQ, hEuler, hq3]
  rw [← hpower]
  calc
    q * (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          (-(q ^ 3)) ^ n * (q ^ 2) ^ Nat.choose n 2 =
        RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          (q * (((-1 : ℂ) ^ n * (-(q ^ 3)) ^ n) *
            (q ^ 2) ^ Nat.choose n 2)) := by ring
    _ = RNotes.Upstream.finiteQPoch (-q) (q ^ 2) n *
          (q * (q ^ (3 * n) * (q ^ 2) ^ Nat.choose n 2)) := by
      rw [hsign]

/-- Both printed series are genuinely absolutely summable on the chapter
disk.  At nonzero base this is inherited from the two limiting Sears series;
at zero base every source summand vanishes. -/
theorem sourceTerms_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) ∧ Summable (rightTerm q) := by
  by_cases hq0 : q = 0
  · subst q
    constructor <;> apply summable_zero.congr <;> intro n
    · simp [leftTerm]
    · simp [rightTerm]
  · have hQ := squaredBaseDomain q hq
    have hleftLimit := limitingRight_summable
      (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) hQ
        (by
          have hEA : (q ^ 3) / (q ^ 2) = q := by field_simp [hq0]
          first | exact hq | (have hsimpa_aux := hq; simp [hEA, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [hEA, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta hEA; simpa [hEA, chapterDomain] using hq) | (delta chapterDomain; simpa [hEA, chapterDomain] using hq) | simpa [hEA, chapterDomain] using hq )
        (qCubed_admissible q hq)
    have hrightLimit := limitingLeft_summable
      (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) hQ
        (qCubed_admissible q hq) (qCubed_admissible q hq)
    constructor
    · exact (hleftLimit.mul_left (q / (1 - q))).congr
        (fun n => scaledLimitingRightTerm_eq_leftTerm q n hq hq0)
    · exact (hrightLimit.mul_left (q / (1 - q) ^ 2)).congr
        (fun n => scaledLimitingLeftTerm_eq_rightTerm q n hq hq0)

/-- The exact source route: (2.1.3), its specialized product prefactor, and
the two termwise initial-factor normalizations. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    limitingLeft (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) =
        (1 - q) *
          limitingRight (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) ∧
      (∀ n : ℕ,
        q / (1 - q) *
            limitingRightTerm (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) n =
          leftTerm q n) ∧
      (∀ n : ℕ,
        q / (1 - q) ^ 2 *
            limitingLeftTerm (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) n =
          rightTerm q n) :=
  ⟨limitingSpecialization q hq hq0,
    (fun n => scaledLimitingRightTerm_eq_leftTerm q n hq hq0),
    (fun n => scaledLimitingLeftTerm_eq_rightTerm q n hq hq0)⟩

/-! ## The source theorem -/

/-- Entry 2.2.2 exactly as printed.  No repaired domain or continuation is
needed: the chapter disk already supplies convergence and denominator
regularity. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, leftSeries, rightSeries, leftTerm, rightTerm]
  · rcases relationToSource q hq hq0 with ⟨hlim, hleft, hright⟩
    have hOneQ : 1 - q ≠ 0 := by
      intro hzero
      have hqone : q = 1 := (sub_eq_zero.mp hzero).symm
      rw [hqone] at hq
      norm_num [chapterDomain] at hq
    have hleftSeries :
        q / (1 - q) *
            limitingRight (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) =
          leftSeries q := by
      rw [limitingRight, leftSeries, ← tsum_mul_left]
      exact tsum_congr hleft
    have hrightSeries :
        q / (1 - q) ^ 2 *
            limitingLeft (q ^ 2) (-q) (q ^ 3) (q ^ 3) (q ^ 2) =
          rightSeries q := by
      rw [limitingLeft, rightSeries, ← tsum_mul_left]
      exact tsum_congr hright
    unfold statement
    rw [← hleftSeries, ← hrightSeries, hlim]
    field_simp [hOneQ]

end RNotes.PartII.Chapter02.Entry_2_2_2


