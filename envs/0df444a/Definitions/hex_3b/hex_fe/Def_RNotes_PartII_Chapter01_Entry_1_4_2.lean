-- Prove2me | Definitions.hex_3b.hex_fe.Def_RNotes_PartII_Chapter01_Entry_1_4_2
-- name    : RNotes_PartII_Chapter01_Entry_1_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:27:46.978433+00:00
-- url     : https://prove2.me/theorems/3bfe8893-80f5-5994-9ab4-39279bb18ce3
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_2
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_2 of the rnote repository at 163a232e.

import Definitions.hex_c5.hex_18.Def_RNotes_PartII_Chapter01_Entry_1_4_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.2

The source obtains this identity from Theorem 1.2.1 by setting `h = 2`,
`B = q`, `t = q²`, `A = a*q`, and `C = -b*q²`.

The printed hypothesis `‖b*q‖ < 1` is combined with the chapter convention
`‖q‖ < 1`.  It does not exclude zeros in the two finite q-Pochhammer
denominators, so their admissibility is stated separately.  The proof reduces
the source series termwise to the `h = 2` Heine transformation and treats the
boundary case `q = 0` directly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_2

open RNotes
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The printed local condition, together with the chapter convention. -/
def sourceDomain (b q : ℂ) : Prop :=
  chapterDomain q ∧ ‖b * q‖ < 1

/--
The two finite q-Pochhammer denominators in the printed summands have no
zero prefix.
-/
def DenominatorAdmissible (a b q : ℂ) : Prop :=
  Heine.DenominatorAdmissible (a * q) (q ^ 2) ∧
    Heine.DenominatorAdmissible (-b * q) q

/-- The summand multiplied by the two products on the left of Entry 1.4.2. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) q n *
      RNotes.Upstream.finiteQPoch (-b * q) q n /
    RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) *
    q ^ n

/-- The series on the left side of Entry 1.4.2. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The summand multiplied by `(-b*q;q)_∞` on the right of Entry 1.4.2. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch q (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n /
    RNotes.Upstream.finiteQPoch (-b * q) q (2 * n + 1) *
    q ^ (2 * n)

/-- The series on the right side of Entry 1.4.2. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- The literal source identity on the explicit analytic domain. -/
noncomputable def statement (a b q : ℂ) : Prop :=
  qPochhammerInfinity q (q ^ 2) *
      qPochhammerInfinity (a * q) (q ^ 2) *
      leftSeries a b q =
    qPochhammerInfinity (-b * q) q * rightSeries a b q

/-! ## Finite product algebra -/

/--
Splitting the first `2n` Euler factors into odd and even exponents gives
`(q;q)_{2n} = (q;q²)_n (q²;q²)_n`.
-/
theorem finite_euler_even_odd (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q (2 * n) =
      RNotes.Upstream.finiteQPoch q (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        ih,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      have heven : q ^ (2 * n) = (q ^ 2) ^ n := by
        rw [← pow_mul]
      have hodd : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
        rw [pow_add, heven]
        ring
      rw [heven, hodd]
      ring

/--
Multiplying matching factors in `(q;q)_n` and `(-q;q)_n` yields
`(q²;q²)_n`.
-/
theorem finite_euler_mul_neg (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n =
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        ← ih]
      have hpow : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hpow]
      ring

/-- The substituted Heine variable `q²` remains in the open unit disk. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/--
The source denominator assumptions shift to the two denominators required by
the specialized Heine transformation.
-/
theorem heineDenominatorAdmissible (a b q : ℂ)
    (hden : DenominatorAdmissible a b q) :
    Heine.DenominatorAdmissible (-b * q ^ 2) q ∧
      Heine.DenominatorAdmissible
        ((a * q) * q ^ 2) (q ^ 2) := by
  constructor
  · first | exact finiteQPoch_shift_ne_zero (-b * q) q hden.2 | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [pow_two, mul_assoc] using finiteQPoch_shift_ne_zero (-b * q) q hden.2
  · first | exact finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1 | (have hsimpa_aux := finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1; simp [pow_two, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1; simp [pow_two, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [pow_two, mul_assoc] using finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1

/-! ## Exact termwise specialization -/

/--
The left Heine summand is `(1+b*q)` times the source's right summand.
-/
theorem heine_leftTerm_eq_factor_rightTerm (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) (n : ℕ) :
    Heine.leftTerm (a * q) q (-b * q ^ 2) q (q ^ 2) n =
      (1 + b * q) * rightTerm a b q n := by
  by_cases hq0 : q = 0
  · subst q
    by_cases hn : n = 0
    · subst n
      simp [Heine.leftTerm, rightTerm]
    · have h2n : 2 * n ≠ 0 := Nat.mul_ne_zero (by norm_num) hn
      simp [Heine.leftTerm, rightTerm, hn, h2n]
  · have hq := hsource.1
    have hq2 := norm_q_sq_lt_one q hq
    have hshift :=
      finiteQPoch_shift_ne_zero (-b * q) q hden.2
    have hshifted :
        RNotes.Upstream.finiteQPoch (-b * q ^ 2) q (2 * n) ≠ 0 := by
      simpa [pow_two, mul_assoc] using hshift (2 * n)
    have hsourceFinite := hden.2 (2 * n + 1)
    have hsourceFinite' :
        RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) ≠ 0 := by
      simpa [mul_comm] using hsourceFinite
    have hshifted' :
        RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) ≠ 0 := by
      simpa [mul_comm] using hshifted
    have hEuler :=
      finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
    have hsplit :=
      Entry_1_4_1.finite_neg_bq_succ_split b q n
    have hsplit' :
        RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) =
          (1 + q * b) *
            RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) := by
      simpa [mul_comm] using hsplit
    have heven := finite_euler_even_odd q n
    have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by
      rw [← pow_mul]
    unfold Heine.leftTerm rightTerm
    field_simp
      [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
    rw [hsplit', heven, hpow]
    ring

/--
The transformed Heine summand is `(1-a*q)` times the source's left summand.
-/
theorem heine_rightTerm_eq_factor_leftTerm (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) (n : ℕ) :
    Heine.rightTerm (a * q) q (-b * q ^ 2) q (q ^ 2) n =
      (1 - a * q) * leftTerm a b q n := by
  by_cases hq0 : q = 0
  · subst q
    by_cases hn : n = 0
    · subst n
      simp [Heine.rightTerm, leftTerm]
    · simp [Heine.rightTerm, leftTerm, hn]
  · have hq := hsource.1
    have hq2 := norm_q_sq_lt_one q hq
    have hshift :=
      finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1
    have hshifted :
        RNotes.Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n ≠ 0 := by
      simpa [pow_succ, pow_two, mul_assoc] using hshift n
    have hsourceFinite := hden.1 (n + 1)
    have hsourceFinite' :
        RNotes.Upstream.finiteQPoch (q * a) (q ^ 2) (n + 1) ≠ 0 := by
      simpa [mul_comm] using hsourceFinite
    have hshifted' :
        RNotes.Upstream.finiteQPoch (q ^ 3 * a) (q ^ 2) n ≠ 0 := by
      simpa [mul_comm] using hshifted
    have hEuler := finiteEulerPochhammer_ne_zero q hq n
    have hsplit :=
      Entry_1_4_1.finite_cq_succ_split a q n
    have hsplit' :
        RNotes.Upstream.finiteQPoch (q * a) (q ^ 2) (n + 1) =
          (1 - q * a) *
            RNotes.Upstream.finiteQPoch (q ^ 3 * a) (q ^ 2) n := by
      simpa [mul_comm] using hsplit
    have hmulneg := finite_euler_mul_neg q n
    have hratio :
        (-b * q ^ 2) / q = -b * q := by
      field_simp [hq0]
    have hproduct :
        (a * q) * q ^ 2 = a * q ^ 3 := by ring
    unfold Heine.rightTerm leftTerm
    rw [hratio, hproduct]
    field_simp
      [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
    rw [hsplit', ← hmulneg]
    ring

/--
The source substitution identifies the whole left Heine series with
`(1+b*q)` times the source's right series.
-/
theorem heine_leftSeries_eq_factor_rightSeries (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    Heine.leftSeries (a * q) q (-b * q ^ 2) q (q ^ 2) =
      (1 + b * q) * rightSeries a b q := by
  rw [Heine.leftSeries, rightSeries, ← tsum_mul_left]
  apply tsum_congr
  exact heine_leftTerm_eq_factor_rightTerm a b q hsource hden

/--
The transformed Heine series is `(1-a*q)` times the source's left series.
-/
theorem heine_rightSeries_eq_factor_leftSeries (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    Heine.rightSeries (a * q) q (-b * q ^ 2) q (q ^ 2) =
      (1 - a * q) * leftSeries a b q := by
  rw [Heine.rightSeries, leftSeries, ← tsum_mul_left]
  apply tsum_congr
  exact heine_rightTerm_eq_factor_leftTerm a b q hsource hden

/-! ## Boundary case and convergence -/

/-- At zero base, every positive-index left summand vanishes. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- At zero base, every positive-index right summand vanishes. -/
theorem rightTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    rightTerm a b 0 (n + 1) = 0 := by
  have hpos : 2 * (n + 1) ≠ 0 := by omega
  simp [rightTerm, hpos]

/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n

/-- The right series has value one at zero base. -/
@[simp] theorem rightSeries_q_zero (a b : ℂ) :
    rightSeries a b 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact rightTerm_q_zero_succ a b n

/-- The source's right series is absolutely summable on the explicit domain. -/
theorem rightSeries_summable (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    Summable (rightTerm a b q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact rightTerm_q_zero_succ a b n
  · have hHeineDen := heineDenominatorAdmissible a b q hden
    have hHeine :=
      Heine.leftSeries_summable
        (a * q) q (-b * q ^ 2) q (q ^ 2)
        hsource.1 hsource.1 hq0
        (norm_q_sq_lt_one q hsource.1) hHeineDen.1
    have hfactor : 1 + b * q ≠ 0 := by
      intro hzero
      apply hden.2 1
      simp [RNotes.Upstream.finiteQPoch, hzero]
    have hscaled :
        Summable (fun n : ℕ => (1 + b * q) * rightTerm a b q n) := by
      apply hHeine.congr
      exact heine_leftTerm_eq_factor_rightTerm a b q hsource hden
    exact (summable_mul_left_iff hfactor).mp hscaled

/-- The source's left series is absolutely summable on the explicit domain. -/
theorem leftSeries_summable (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    Summable (leftTerm a b q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact leftTerm_q_zero_succ a b n
  · have hHeineDen := heineDenominatorAdmissible a b q hden
    have hHeine :=
      Heine.rightSeries_summable
        (a * q) q (-b * q ^ 2) q (q ^ 2)
        hsource.1 hsource.1 (norm_q_sq_lt_one q hsource.1)
        hHeineDen.2
    have hfactor : 1 - a * q ≠ 0 := by
      intro hzero
      apply hden.1 1
      simp [RNotes.Upstream.finiteQPoch, hzero]
    have hscaled :
        Summable (fun n : ℕ => (1 - a * q) * leftTerm a b q n) := by
      apply hHeine.congr
      exact heine_rightTerm_eq_factor_leftTerm a b q hsource hden
    exact (summable_mul_left_iff hfactor).mp hscaled

/-! ## Infinite product algebra and capstones -/

/-- The product `(-b*q;q)_∞` splits off its initial factor. -/
theorem qPochhammerInfinity_neg_bq_one_step (b q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (-b * q) q =
      (1 + b * q) * qPochhammerInfinity (-b * q ^ 2) q :=
  Entry_1_4_1.qPochhammerInfinity_neg_bq_one_step b q hq

/-- The product `(a*q;q²)_∞` splits off its initial factor. -/
theorem qPochhammerInfinity_aq_one_step (a q : ℂ)
    (hq : chapterDomain q) :
    qPochhammerInfinity (a * q) (q ^ 2) =
      (1 - a * q) * qPochhammerInfinity (a * q ^ 3) (q ^ 2) :=
  Entry_1_4_1.qPochhammerInfinity_cq_one_step a q hq

/--
The printed norm condition does not imply finite denominator admissibility.
For example, it allows the first `(a*q;q²)` factor to vanish.
-/
theorem sourceDomain_not_denominatorAdmissible :
    ∃ a b q : ℂ,
      sourceDomain b q ∧ ¬ DenominatorAdmissible a b q := by
  refine ⟨2, 0, 1 / 2, ?_, ?_⟩
  · norm_num [sourceDomain, chapterDomain]
  · intro hden
    have h := hden.1 1
    norm_num [RNotes.Upstream.finiteQPoch] at h

/--
The two termwise identities certify the exact specialization of Theorem
1.2.1, including the shifted first factors.
-/
theorem relationToHeine (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    Heine.leftSeries (a * q) q (-b * q ^ 2) q (q ^ 2) =
        (1 + b * q) * rightSeries a b q ∧
      Heine.rightSeries (a * q) q (-b * q ^ 2) q (q ^ 2) =
        (1 - a * q) * leftSeries a b q :=
  ⟨heine_leftSeries_eq_factor_rightSeries a b q hsource hden,
    heine_rightSeries_eq_factor_leftSeries a b q hsource hden⟩

/--
Entry 1.4.2 on the explicit analytic domain.  The `q = 0` endpoint is direct;
elsewhere the result is the stated `h = 2` Heine specialization.
-/
theorem identity (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    statement a b q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, qPochhammerInfinity, qPochhammerFactor]
  · have hHeineDen := heineDenominatorAdmissible a b q hden
    have htransform :=
      Heine.transformation_crossMultiplied
        (a * q) q (-b * q ^ 2) q (q ^ 2)
        hsource.1 hsource.1 hq0
        (norm_q_sq_lt_one q hsource.1)
        hHeineDen.1 hHeineDen.2
    have hproduct :
        (a * q) * q ^ 2 = a * q ^ 3 := by ring
    rw [hproduct] at htransform
    rw [heine_leftSeries_eq_factor_rightSeries a b q hsource hden,
      heine_rightSeries_eq_factor_leftSeries a b q hsource hden]
      at htransform
    have hneg :=
      qPochhammerInfinity_neg_bq_one_step b q hsource.1
    have haq :=
      qPochhammerInfinity_aq_one_step a q hsource.1
    have hqsplit := qPochhammerInfinity_even_odd q q hsource.1
    have hqsplit' :
        qPochhammerInfinity q q =
          qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      simpa [pow_two] using hqsplit
    have hq2ne :
        qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2)
        (norm_q_sq_lt_one q hsource.1)
        (norm_q_sq_lt_one q hsource.1)
    rw [statement]
    apply (mul_right_cancel₀ hq2ne)
    calc
      (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (a * q) (q ^ 2) *
            leftSeries a b q) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity q q *
          qPochhammerInfinity (a * q ^ 3) (q ^ 2) *
          ((1 - a * q) * leftSeries a b q) := by
        rw [hqsplit', haq]
        ring
      _ = qPochhammerInfinity (-b * q ^ 2) q *
          qPochhammerInfinity (q ^ 2) (q ^ 2) *
          ((1 + b * q) * rightSeries a b q) :=
        htransform.symm
      _ = (qPochhammerInfinity (-b * q) q *
            rightSeries a b q) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
        rw [hneg]
        ring

end RNotes.PartII.Chapter01.Entry_1_4_2


