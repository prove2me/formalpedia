-- Prove2me | Definitions.hex_c8.hex_b2.Def_RNotes_PartII_Chapter01_Entry_1_5_4
-- name    : RNotes_PartII_Chapter01_Entry_1_5_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:01:40.972368+00:00
-- url     : https://prove2.me/theorems/c8b2e4f1-f953-515b-83f2-39c5747bda2f
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_5_4
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_5_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_5_4 of the rnote repository at 163a232e.

import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.5.4

Andrews--Berndt, Part II, Entry 1.5.4, printed pages 23--24 (one-based
chapter PDF pages 19--20), states

    (q;q²)∞ ∑ n≥0 q^(2n²-n)/(q²;q²)_n
      = ∑ n≥0 (-1)^n q^(n(n+3)/2)/(q²;q²)_n.

The source derives an intermediate series from (1.2.6), splits each
positive-index summand into three pieces, and cancels two shifted copies of
the same alternating series.  Here that cancellation is isolated as a
termwise telescoping identity.  We obtain the intermediate series from the
denominator-free Entry 1.5.2 by the equivalent specialization
`a=-1/sqrt(q)`, and use Entry 1.5.3's explicit reciprocal-product lemma for
the final normalization.
-/

namespace RNotes.PartII.Chapter01.Entry_1_5_4

open RNotes
open scoped BigOperators

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand in Entry 1.5.4. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n ^ 2 - n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The left series. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The alternating summand on the right. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      q ^ (RNotesQseries.triangular n + n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The alternating right series. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- Entry 1.5.4 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  qPochhammerInfinity q (q ^ 2) * leftSeries q = rightSeries q

/-! ## Absolute convergence of the alternating square-denominator series -/

/-- A general Euler-type term with the sign-paired denominator
`(q²;q²)_n`. -/
noncomputable def squareEulerTerm (c q : ℂ) (n : ℕ) : ℂ :=
  c ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- Quadratic Euler decay remains summable after replacing `(q;q)_n` by
`(q²;q²)_n`. -/
theorem squareEulerTerm_summable (c q : ℂ) (hq : chapterDomain q) :
    Summable (squareEulerTerm c q) := by
  have hnegInf : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q hq hnegInf
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (-q) q 0)⁻¹).trans (hC 0)
  have heuler := Entry_1_4_8.eulerParameterSeries_summable q c hq
  have hmajor : Summable (fun n : ℕ =>
      C * ‖Entry_1_4_6.eulerParameterTerm q c n‖) :=
    heuler.norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hnegden : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
    have hq2den := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
    rw [Entry_1_5_3.finiteSignPair_split q n, hz, mul_zero] at hq2den
    exact hq2den rfl
  have hterm :
      squareEulerTerm c q n =
        Entry_1_4_6.eulerParameterTerm q c n *
          (RNotes.Upstream.finiteQPoch (-q) q n)⁻¹ := by
    unfold squareEulerTerm Entry_1_4_6.eulerParameterTerm
    rw [Entry_1_5_3.finiteSignPair_split]
    field_simp [hqden, hnegden]
  rw [hterm, norm_mul]
  simpa [mul_comm] using
    (mul_le_mul_of_nonneg_left (hC n)
      (norm_nonneg (Entry_1_4_6.eulerParameterTerm q c n)))

/-- The right series is absolutely summable. -/
theorem rightTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (rightTerm q) := by
  have h := squareEulerTerm_summable (-q) q hq
  apply h.congr
  intro n
  unfold squareEulerTerm rightTerm
  rw [show -q = (-1 : ℂ) * q by ring, mul_pow, pow_add]
  ring

/-! ## The source's three-piece cancellation -/

/-- The bracketed intermediate summand on source page 24.  Its zero term is
the isolated constant `2`; positive terms use `(-q;q)_(n-1)`. -/
noncomputable def auxiliaryTerm (q : ℂ) : ℕ → ℂ
  | 0 => 2
  | n + 1 =>
      (-1 : ℂ) ^ (n + 1) *
          q ^ RNotesQseries.triangular n /
        (RNotes.Upstream.finiteQPoch q q (n + 1) *
          RNotes.Upstream.finiteQPoch (-q) q n)

/-- The intermediate bracketed series. -/
noncomputable def auxiliarySeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, auxiliaryTerm q n

/-- A positive auxiliary summand is a telescoping difference of the Entry
1.5.3 right summand plus one Entry 1.5.4 right summand.  This is the rigorous
form of the source's three-line cancellation. -/
theorem auxiliaryTerm_succ (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    auxiliaryTerm q (n + 1) =
      -Entry_1_5_3.rightTerm q n +
        Entry_1_5_3.rightTerm q (n + 1) + rightTerm q (n + 1) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hDn := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hDsucc := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (n + 1)
  have hDq := finiteEulerPochhammer_ne_zero q hq n
  have hqn := finiteEulerPochhammer_ne_zero q hq (n + 1)
  have hneg : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    rw [Entry_1_5_3.finiteSignPair_split q n, hz, mul_zero] at hDn
    exact hDn rfl
  have htri :
      RNotesQseries.triangular (n + 1) =
      RNotesQseries.triangular n + (n + 1) := by
    exact RNotesQseries.triangular_succ n
  have hqSucc :
      RNotes.Upstream.finiteQPoch q q (n + 1) =
        RNotes.Upstream.finiteQPoch q q n * (1 - q ^ (n + 1)) := by
    rw [RNotes.Upstream.finiteQPoch_succ, pow_succ]
    ring
  have hfactor :
      q ^ 2 * (q ^ 2) ^ n = (q ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hQSucc :
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n + 1) =
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          (1 - (q ^ (n + 1)) ^ 2) := by
    rw [RNotes.Upstream.finiteQPoch_succ, hfactor]
  have hx : 1 - q ^ (n + 1) ≠ 0 := by
    intro hz
    rw [hqSucc, hz, mul_zero] at hqn
    exact hqn rfl
  have hx2 : 1 - (q ^ (n + 1)) ^ 2 ≠ 0 := by
    intro hz
    rw [hQSucc, hz, mul_zero] at hDsucc
    exact hDsucc rfl
  unfold Entry_1_5_3.rightTerm rightTerm
  simp only [auxiliaryTerm]
  rw [htri, show (-1 : ℂ) ^ (n + 1) =
      -((-1 : ℂ) ^ n) by rw [pow_succ]; ring, pow_add,
    Entry_1_5_3.finiteSignPair_split q n, hqSucc, hQSucc]
  field_simp [hDn, hDsucc, hDq, hqn, hneg, hx, hx2]
  rw [Entry_1_5_3.finiteSignPair_split q n,
    show q ^ (RNotesQseries.triangular n + (n + 1) + (n + 1)) =
        q ^ RNotesQseries.triangular n *
          (q ^ (n + 1)) ^ 2 by rw [pow_add, pow_add]; ring]
  ring

/-- The intermediate series is summable because its positive tail is the
sum of three absolutely summable sequences. -/
theorem auxiliaryTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (auxiliaryTerm q) := by
  have hnew := rightTerm_summable q hq
  have hEntry3 : Summable (Entry_1_5_3.rightTerm q) := by
    exact (squareEulerTerm_summable (-1) q hq).congr
      (fun n => by
        unfold squareEulerTerm Entry_1_5_3.rightTerm
        rfl)
  have hEntry3Shift :
      Summable (fun n : ℕ => Entry_1_5_3.rightTerm q (n + 1)) := by
    simpa [Function.comp_def] using
      hEntry3.comp_injective Nat.succ_injective
  have hnewShift : Summable (fun n : ℕ => rightTerm q (n + 1)) := by
    simpa [Function.comp_def] using
      hnew.comp_injective Nat.succ_injective
  have htail : Summable (fun n : ℕ => auxiliaryTerm q (n + 1)) := by
    apply (hEntry3.neg.add hEntry3Shift).add hnewShift |>.congr
    intro n
    exact (auxiliaryTerm_succ q n hq).symm
  exact (summable_nat_add_iff (f := auxiliaryTerm q) 1).1
    (by simpa [Nat.add_comm] using htail)

/-- The source's bracketed intermediate series equals the final alternating
series: the two Entry 1.5.3 copies telescope and the two initial `1`s cancel
the isolated constant `2`. -/
theorem auxiliarySeries_eq_rightSeries (q : ℂ) (hq : chapterDomain q) :
    auxiliarySeries q = rightSeries q := by
  have hEntry3 : Summable (Entry_1_5_3.rightTerm q) := by
    exact (squareEulerTerm_summable (-1) q hq).congr
      (fun n => by
        unfold squareEulerTerm Entry_1_5_3.rightTerm
        rfl)
  have hEntry3Shift :
      Summable (fun n : ℕ => Entry_1_5_3.rightTerm q (n + 1)) := by
    simpa [Function.comp_def] using
      hEntry3.comp_injective Nat.succ_injective
  have hnew := rightTerm_summable q hq
  have hnewShift : Summable (fun n : ℕ => rightTerm q (n + 1)) := by
    simpa [Function.comp_def] using
      hnew.comp_injective Nat.succ_injective
  have haux := auxiliaryTerm_summable q hq
  rw [auxiliarySeries, rightSeries, haux.tsum_eq_zero_add]
  rw [tsum_congr fun n => auxiliaryTerm_succ q n hq]
  rw [(hEntry3.neg.add hEntry3Shift).tsum_add hnewShift,
    hEntry3.neg.tsum_add hEntry3Shift, tsum_neg]
  rw [hEntry3.tsum_eq_zero_add, hnew.tsum_eq_zero_add]
  simp [auxiliaryTerm, Entry_1_5_3.rightTerm, rightTerm]
  ring

/-! ## Specialization of Entry 1.5.2 -/

/-- The inverse-square-root parameter produces the left monomial of Entry
1.5.4. -/
theorem specializedLeftMonomial (r q : ℂ) (n : ℕ)
    (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    (-r⁻¹) ^ (2 * n) * r ^ (4 * n ^ 2) =
      q ^ (2 * n ^ 2 - n) := by
  have hle : n ≤ 2 * n ^ 2 := by
    nlinarith [sq_nonneg (n : ℤ)]
  have hsub : 2 * n ^ 2 - n + n = 2 * n ^ 2 :=
    Nat.sub_add_cancel hle
  rw [(by simp : Even (2 * n)).neg_pow, inv_pow, ← hr, ← pow_mul]
  field_simp [pow_ne_zero _ hr0]
  rw [← pow_add]
  congr 1
  omega

/-- Consequently the specialized left summands agree. -/
theorem specializedLeftTerm (r q : ℂ) (n : ℕ)
    (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    Entry_1_5_2.leftTerm (-r⁻¹) r n = leftTerm q n := by
  unfold Entry_1_5_2.leftTerm leftTerm
  rw [specializedLeftMonomial r q n hr hr0]
  have hbase : r ^ 4 = q ^ 2 := by
    rw [← hr]
    ring
  rw [hbase]

/-- The specialized left series is the source's left series. -/
theorem specializedLeftSeries (r q : ℂ)
    (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    Entry_1_5_2.leftSeries (-r⁻¹) r = leftSeries q := by
  rw [Entry_1_5_2.leftSeries, leftSeries]
  exact tsum_congr fun n => specializedLeftTerm r q n hr hr0

/-- At a positive index, the inverse-square-root parameter leaves the
preceding triangular exponent. -/
theorem specializedRightMonomial_succ (r q : ℂ) (n : ℕ)
    (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    (-r⁻¹) ^ (n + 1) * r ^ ((n + 1) ^ 2) =
      (-1 : ℂ) ^ (n + 1) *
        q ^ RNotesQseries.triangular n := by
  have htri := RNotesQseries.two_mul_triangular n
  have hexp :
      n + 1 + 2 * RNotesQseries.triangular n = (n + 1) ^ 2 := by
    rw [htri]
    ring
  rw [show -r⁻¹ = (-1 : ℂ) * r⁻¹ by ring, mul_pow, inv_pow,
    ← hr, ← pow_mul]
  field_simp [pow_ne_zero _ hr0]
  rw [← pow_add]
  congr 2
  exact hexp.symm

/-- The zero-index specialized continued term supplies the isolated `2` in
the source's bracket. -/
theorem specializedExtendedRightTerm_zero (r q : ℂ)
    (hq : chapterDomain q) (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    Entry_1_5_2.extendedRightTerm (-r⁻¹) r 0 =
      qPochhammerInfinity (-q) q * auxiliaryTerm q 0 := by
  have hparam : -r⁻¹ * r = (-1 : ℂ) := by field_simp
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-1) q hq 1
  unfold Entry_1_5_2.extendedRightTerm auxiliaryTerm
  simp only [pow_zero, OfNat.ofNat, RNotes.Upstream.finiteQPoch_zero]
  rw [hparam, hr]
  norm_num
  rw [hsplit]
  norm_num [RNotes.Upstream.finiteQPoch]
  ring

/-- Every positive specialized continued term is the global product times
the corresponding source auxiliary summand. -/
theorem specializedExtendedRightTerm_succ (r q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    Entry_1_5_2.extendedRightTerm (-r⁻¹) r (n + 1) =
      qPochhammerInfinity (-q) q * auxiliaryTerm q (n + 1) := by
  have hqden := finiteEulerPochhammer_ne_zero q hq (n + 1)
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hD2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hneg : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    rw [Entry_1_5_3.finiteSignPair_split q n, hz, mul_zero] at hD2
    exact hD2 rfl
  have hparam :
      -r⁻¹ * r * (r ^ 2) ^ (n + 1) = -q ^ (n + 1) := by
    have hinv : -r⁻¹ * r = (-1 : ℂ) := by field_simp
    rw [hinv, hr]
    ring
  have hmono := specializedRightMonomial_succ r q n hr hr0
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-q) q hq n
  have hshift : -q * q ^ n = -q ^ (n + 1) := by
    rw [pow_succ]
    ring
  unfold Entry_1_5_2.extendedRightTerm
  simp only [auxiliaryTerm]
  rw [hparam, hr]
  calc
    qPochhammerInfinity (-q ^ (n + 1)) q *
          (-r⁻¹) ^ (n + 1) * r ^ ((n + 1) ^ 2) /
          RNotes.Upstream.finiteQPoch q q (n + 1) =
        qPochhammerInfinity (-q ^ (n + 1)) q *
          ((-r⁻¹) ^ (n + 1) * r ^ ((n + 1) ^ 2)) /
          RNotes.Upstream.finiteQPoch q q (n + 1) := by ring
    _ = qPochhammerInfinity (-q ^ (n + 1)) q *
          ((-1 : ℂ) ^ (n + 1) *
            q ^ RNotesQseries.triangular n) /
          RNotes.Upstream.finiteQPoch q q (n + 1) := by rw [hmono]
    _ = (RNotes.Upstream.finiteQPoch (-q) q n *
          qPochhammerInfinity (-q ^ (n + 1)) q) *
          ((-1 : ℂ) ^ (n + 1) *
            q ^ RNotesQseries.triangular n /
            (RNotes.Upstream.finiteQPoch q q (n + 1) *
              RNotes.Upstream.finiteQPoch (-q) q n)) := by
      field_simp [hqden, hneg]
    _ = qPochhammerInfinity (-q) q *
          ((-1 : ℂ) ^ (n + 1) *
            q ^ RNotesQseries.triangular n /
            (RNotes.Upstream.finiteQPoch q q (n + 1) *
              RNotes.Upstream.finiteQPoch (-q) q n)) := by
      rw [hshift] at hsplit
      rw [← hsplit]

/-- The entire specialized continued series is the source's bracketed
intermediate series multiplied by `(-q;q)∞`. -/
theorem specializedExtendedRightSeries (r q : ℂ)
    (hq : chapterDomain q) (hr : r ^ 2 = q) (hr0 : r ≠ 0) :
    Entry_1_5_2.extendedRightSeries (-r⁻¹) r =
      qPochhammerInfinity (-q) q * auxiliarySeries q := by
  rw [Entry_1_5_2.extendedRightSeries, auxiliarySeries,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => exact specializedExtendedRightTerm_zero r q hq hr hr0
  | succ n => exact specializedExtendedRightTerm_succ r q n hq hr hr0

/-! ## Zero base and source identity -/

/-- Positive left summands vanish at the zero base. -/
theorem leftTerm_zero_succ (n : ℕ) : leftTerm 0 (n + 1) = 0 := by
  have hlt : n + 1 < 2 * (n + 1) ^ 2 := by
    nlinarith
  have hexp : 2 * (n + 1) ^ 2 - (n + 1) ≠ 0 := by
    omega
  simp [leftTerm, hexp]

/-- Positive right summands vanish at the zero base. -/
theorem rightTerm_zero_succ (n : ℕ) : rightTerm 0 (n + 1) = 0 := by
  simp [rightTerm, RNotesQseries.triangular]

@[simp] theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_zero_succ n

@[simp] theorem rightSeries_zero : rightSeries 0 = 1 := by
  rw [rightSeries, tsum_eq_single 0]
  · simp [rightTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact rightTerm_zero_succ n

/-- Entry 1.5.4.  The source's cancellation is represented by
`auxiliaryTerm_succ`; the final product normalization reuses the elementary
reciprocal identity isolated for Entry 1.5.3. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, qPochhammerInfinity, qPochhammerFactor]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q zero_lt_two
    have hr0 : r ≠ 0 := by
      intro hz
      subst r
      simp at hr
      exact hq0 hr.symm
    have hrDomain := Entry_1_5_3.squareRoot_chapterDomain r q hq hr
    have hentry := Entry_1_5_2.correctedIdentity (-r⁻¹) r hrDomain
    rw [Entry_1_5_2.correctedStatement,
      specializedLeftSeries r q hr hr0,
      specializedExtendedRightSeries r q hq hr hr0,
      auxiliarySeries_eq_rightSeries q hq] at hentry
    rw [statement, hentry]
    calc
      qPochhammerInfinity q (q ^ 2) *
            (qPochhammerInfinity (-q) q * rightSeries q) =
          (qPochhammerInfinity (-q) q *
            qPochhammerInfinity q (q ^ 2)) * rightSeries q := by ring
      _ = rightSeries q := by
        rw [Entry_1_5_3.reciprocalProduct q hq, one_mul]

/-- The formal statement is literally the source's displayed identity; the
auxiliary series only records and verifies the source's intermediate
cancellation. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftSeries q = rightSeries q :=
  identity q hq

end RNotes.PartII.Chapter01.Entry_1_5_4


