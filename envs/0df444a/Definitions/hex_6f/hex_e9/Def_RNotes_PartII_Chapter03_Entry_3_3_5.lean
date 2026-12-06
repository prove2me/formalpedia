-- Prove2me | Definitions.hex_6f.hex_e9.Def_RNotes_PartII_Chapter03_Entry_3_3_5
-- name    : RNotes_PartII_Chapter03_Entry_3_3_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:39:56.847022+00:00
-- url     : https://prove2.me/theorems/6fe9c4a6-abf4-5f2f-b7c8-9b184b60ccfd
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_3_5
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_3_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_3_5 of the rnote repository at 10f18208.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_d1.hex_ea.Def_RNotes_PartII_Chapter02_LimitingSearsThomae
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.3.5

Ramanujan's last entry in Section 3.3 is a transformed `1ψ1` identity.  The
book first applies the limiting Sears--Thomae transformation twice, joins the
two resulting unilateral series into a bilateral series, and evaluates that
series by `1ψ1`.  We retain this elementary transformation architecture using
the repository's analytic versions of both summations; no meromorphic
continuation is introduced.

There is a source-domain defect.  The printed annulus is
`|q/a| < |1/b| < 1`, but the final `1ψ1` specialization
`(A,B,z)=(c/a,-q/a,-1/b)` requires `|q/c| < |1/b|`.  The printed condition
also permits a zero factor in `(aq/c;q)_n`.  The theorem below therefore adds
the missing annulus inequality, excludes the singular base endpoint used by
the analytic proof, and records all four displayed denominator families
explicitly.
-/

namespace RNotes.PartII.Chapter03.Entry_3_3_5

open RNotes
open Chapter02
open RamanujanOnePsiOne

/-! ## Literal source statement and its regular locus -/

/-- The Chapter 3 base condition together with the inequalities and nonzero
parameters printed immediately before equation (3.3.13). -/
def printedDomain (a b c q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖q / a‖ < ‖1 / b‖ ∧ ‖1 / b‖ < 1 ∧ a * b * c ≠ 0

/-- The corrected analytic domain.  The additional `q/c` inequality is the
annulus condition actually obtained from equation (3.1.4); `q ≠ 0` is needed
by the repository's elementary analytic `1ψ1` proof. -/
def correctedDomain (a b c q : ℂ) : Prop :=
  printedDomain a b c q ∧ ‖q / c‖ < ‖1 / b‖ ∧ q ≠ 0

/-- Regularity of the four finite q-Pochhammer denominator families displayed
in (3.3.13).  Three are forced by the corrected norm inequalities, but listing
all four keeps the ordinary quotient notation auditable. -/
def DenominatorAdmissible (a b c q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (-q / a) q n ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (-q / b) q n ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (a * q / c) q n ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (b * q / c) q n ≠ 0)

/-- The first unilateral summand in (3.3.13), with
`q^(n(n-1)/2)` represented by `q^(choose n 2)`. -/
noncomputable def firstTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q / c) q n /
      (Upstream.finiteQPoch (-q / a) q n *
        Upstream.finiteQPoch (-q / b) q n) *
    (c / (a * b)) ^ n * q ^ Nat.choose n 2

/-- The first unilateral series in (3.3.13). -/
noncomputable def firstSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm a b c q n

/-- The second source summand, reindexed by writing its printed index as
`n=m+1`.  Thus its quadratic exponent is `choose (m+2) 2`. -/
noncomputable def secondTerm (a b c q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q / c) q m /
      (Upstream.finiteQPoch (a * q / c) q (m + 1) *
        Upstream.finiteQPoch (b * q / c) q (m + 1)) *
    (a * b / c) ^ (m + 1) * q ^ Nat.choose (m + 2) 2

/-- The second unilateral series in (3.3.13), with source indices `n ≥ 1`. -/
noncomputable def secondSeries (a b c q : ℂ) : ℂ :=
  ∑' m : ℕ, secondTerm a b c q m

/-- The paired theta summand printed on the right of (3.3.13). -/
noncomputable def thetaTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  (a ^ n * b ^ n / c ^ n +
      c ^ (n + 1) / (a ^ (n + 1) * b ^ (n + 1))) *
    q ^ (n * (n + 1) / 2)

/-- The unilateral presentation of the bilateral theta series on the right
of (3.3.13). -/
noncomputable def thetaSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, thetaTerm a b c q n

/-- The infinite-product coefficient multiplying the theta series in the
literal right-hand side of (3.3.13). -/
noncomputable def sourceCoefficient (a b c q : ℂ) : ℂ :=
  qPochhammerInfinity (-q / c) q /
    (qPochhammerInfinity (a * q / c) q *
      qPochhammerInfinity (b * q / c) q *
      qPochhammerInfinity (-q / a) q *
      qPochhammerInfinity (-q / b) q)

/-- The product form (3.3.14), obtained from the theta series by Jacobi's
triple product. -/
noncomputable def sourceProduct (a b c q : ℂ) : ℂ :=
  (qPochhammerInfinity (-q / c) q *
      qPochhammerInfinity q q *
      qPochhammerInfinity (-(a * b * q / c)) q *
      qPochhammerInfinity (-(c / (a * b))) q) /
    (qPochhammerInfinity (a * q / c) q *
      qPochhammerInfinity (b * q / c) q *
      qPochhammerInfinity (-q / a) q *
      qPochhammerInfinity (-q / b) q)

/-- Entry 3.3.5, equation (3.3.13), in its literal two-series form. -/
noncomputable def statement (a b c q : ℂ) : Prop :=
  firstSeries a b c q +
      (1 + a⁻¹) * (1 + b⁻¹) * secondSeries a b c q =
    sourceCoefficient a b c q * thetaSeries a b c q

/-! ## Certificate for the printed-domain defect -/

/-- The printed inequalities permit `(q,a,b,c)=(1/2,2,2,1)`, where the first
factor in the displayed denominator `(aq/c;q)_1` is zero. -/
theorem printedDomain_allows_zero_aqDenominator :
    printedDomain 2 2 1 (1 / 2) ∧
      Upstream.finiteQPoch
        ((2 : ℂ) * (1 / 2) / 1) (1 / 2) 1 = 0 := by
  constructor
  · norm_num [printedDomain, Complex.norm_real]
  · norm_num [Upstream.finiteQPoch]

/-! ## Consequences of the corrected domain -/

/-- The corrected domain makes every source parameter nonzero.  This packages
the repeated cancellation side conditions used by both Sears
specializations and the theta-product bridge. -/
private theorem parameter_ne_zero {a b c q : ℂ}
    (h : correctedDomain a b c q) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ q ≠ 0 := by
  rcases h with ⟨⟨_hq, _hqa, _hbInv, habc⟩, _hqc, hq0⟩
  have hab : a * b ≠ 0 := (mul_ne_zero_iff.mp habc).1
  exact ⟨(mul_ne_zero_iff.mp hab).1, (mul_ne_zero_iff.mp hab).2,
    (mul_ne_zero_iff.mp habc).2, hq0⟩

/-- The missing `q/c` annulus inequality is equivalently the geometric bound
`‖bq/c‖<1` used by both the second Sears transformation and `1ψ1`. -/
theorem norm_bq_div_c_lt_one {a b c q : ℂ}
    (h : correctedDomain a b c q) : ‖b * q / c‖ < 1 := by
  have hb := (parameter_ne_zero h).2.1
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hmul := mul_lt_mul_of_pos_left h.2.1 hbpos
  calc
    ‖b * q / c‖ = ‖b‖ * ‖q / c‖ := by
      rw [show b * q / c = b * (q / c) by ring, norm_mul]
    _ < ‖b‖ * ‖1 / b‖ := hmul
    _ = 1 := by
      rw [← norm_mul]
      field_simp [hb]
      simp

/-- The printed `|q/a|` inequality implies that the first lower Sears
parameter has norm less than one. -/
theorem norm_q_div_a_lt_one {a b c q : ℂ}
    (h : correctedDomain a b c q) : ‖q / a‖ < 1 :=
  h.1.2.1.trans h.1.2.2.1

/-- The Chapter 3 disk and `|1/b|<1` make the other negative lower
parameter strictly contractive. -/
theorem norm_q_div_b_lt_one {a b c q : ℂ}
    (h : correctedDomain a b c q) : ‖q / b‖ < 1 := by
  rw [show q / b = q * (1 / b) by ring, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg q) h.1.1 h.1.2.2.1.le

/-- Removing the first finite q-Pochhammer factor preserves admissibility of
the shifted family. -/
theorem denominatorAdmissible_shift (x q : ℂ)
    (h : ∀ n : ℕ, Upstream.finiteQPoch x q n ≠ 0) :
    ∀ n : ℕ, Upstream.finiteQPoch (x * q) q n ≠ 0 := by
  intro n
  have htotal := h (1 + n)
  rw [finiteQPoch_add x q 1 n] at htotal
  simpa using right_ne_zero_of_mul htotal

/-! ## The first limiting Sears--Thomae specialization -/

/-- With `(A,B,D,E)=(q,-q/c,-q/a,-q/b)`, one limiting Sears left term is
exactly the first summand of (3.3.13). -/
theorem firstTerm_eq_limitingLeftTerm {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (n : ℕ) :
    firstTerm a b c q n =
      LimitingSearsThomae.limitingLeftTerm
        q (-q / c) (-q / a) (-q / b) q n := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hEuler := finiteEulerPochhammer_ne_zero q h.1.1 n
  have hpower :
      (-1 : ℂ) ^ n * (-(c / (a * b))) ^ n = (c / (a * b)) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  unfold firstTerm LimitingSearsThomae.limitingLeftTerm
  field_simp [ha, hb, hc, hq0, hEuler]
  have hnumerator :
      Upstream.finiteQPoch (-(q / c)) q n * (-1 : ℂ) ^ n *
          (-(c / (a * b))) ^ n =
        Upstream.finiteQPoch (-(q / c)) q n * (c / (a * b)) ^ n := by
    rw [mul_assoc, hpower]
  rw [hnumerator]

/-- The transformed Sears term is the nonnegative `1ψ1` coefficient for
`(A,B,Q,z)=(c/a,-q/a,q,-1/b)`. -/
theorem firstLimitingRightTerm_eq_positiveTerm {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (n : ℕ) :
    LimitingSearsThomae.limitingRightTerm
        q (-q / c) (-q / a) (-q / b) q n =
      positiveTerm (c / a) (-q / a) q (-1 / b) n := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hEuler := finiteEulerPochhammer_ne_zero q h.1.1 n
  unfold LimitingSearsThomae.limitingRightTerm positiveTerm
  have hparam : (-q / a) / (-q / c) = c / a := by
    field_simp [ha, hc, hq0]
  rw [hparam]
  field_simp [ha, hb, hc, hq0, hEuler]

/-- Equation (3.3.15): the first source series is `(1+b⁻¹)` times the
nonnegative half of the specialized bilateral `1ψ1` series. -/
theorem firstSeries_eq_scaledPositive {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    firstSeries a b c q =
      (1 + b⁻¹) * positiveSeries (c / a) (-q / a) q (-1 / b) := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hB0 : -q / c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq0) hc
  have hD0 : -q / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq0) ha
  have hE0 : -q / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq0) hb
  have hEAParam : (-q / b) / q = -1 / b := by field_simp [hb, hq0]
  have hEA : ‖(-q / b) / q‖ < 1 := by
    rw [hEAParam, show -1 / b = -(1 / b) by ring, norm_neg]
    exact h.1.2.2.1
  have hsears := LimitingSearsThomae.limitingSearsThomae_crossMultiplied
    q (-q / c) (-q / a) (-q / b) q h.1.1 hq0 hq0 hB0 hD0 hE0
      h.1.1 hEA hden.1 hden.2.1
  have hleft :
      LimitingSearsThomae.limitingLeft
          q (-q / c) (-q / a) (-q / b) q =
        firstSeries a b c q := by
    unfold LimitingSearsThomae.limitingLeft firstSeries
    exact tsum_congr fun n => (firstTerm_eq_limitingLeftTerm h n).symm
  have hright :
      LimitingSearsThomae.limitingRight
          q (-q / c) (-q / a) (-q / b) q =
        positiveSeries (c / a) (-q / a) q (-1 / b) := by
    unfold LimitingSearsThomae.limitingRight positiveSeries
    exact tsum_congr fun n => firstLimitingRightTerm_eq_positiveTerm h n
  rw [hleft, hright] at hsears
  rw [hEAParam] at hsears
  have hshift := qPochhammerInfinity_one_step (-1 / b) q h.1.1
  have hshiftParam : (-1 / b) * q = -q / b := by field_simp [hb]
  rw [hshiftParam] at hshift
  have hPoch : qPochhammerInfinity (-q / b) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q / b) q (by simpa [norm_neg] using norm_q_div_b_lt_one h) h.1.1
  rw [hshift] at hsears
  apply mul_left_cancel₀ hPoch
  calc
    qPochhammerInfinity (-q / b) q * firstSeries a b c q =
        (1 - -1 / b) * qPochhammerInfinity (-q / b) q *
          positiveSeries (c / a) (-q / a) q (-1 / b) := hsears
    _ = qPochhammerInfinity (-q / b) q *
          ((1 + b⁻¹) *
            positiveSeries (c / a) (-q / a) q (-1 / b)) := by
      ring

/-! ## The second limiting Sears--Thomae specialization -/

/-- Splitting the first factor from a finite q-Pochhammer product, in the
orientation used by the reindexed second source series. -/
theorem finiteQPoch_succ_eq_first_mul_shift (x q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch x q (m + 1) =
      (1 - x) * Upstream.finiteQPoch (x * q) q m := by
  have hsplit := finiteQPoch_add x q 1 m
  calc
    Upstream.finiteQPoch x q (m + 1) =
        Upstream.finiteQPoch x q (1 + m) := by rw [Nat.add_comm]
    _ = Upstream.finiteQPoch x q 1 *
        Upstream.finiteQPoch (x * q ^ 1) q m := hsplit
    _ = (1 - x) * Upstream.finiteQPoch (x * q) q m := by
      simp [Upstream.finiteQPoch]

/-- After the source index is written as `m+1`, the second summand is a
constant multiple of limiting Sears with
`(A,B,D,E)=(q,-q/c,aq²/c,bq²/c)`. -/
theorem secondTerm_eq_scaledLimitingLeftTerm {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) (m : ℕ) :
    secondTerm a b c q m =
      (a * b * q /
          (c * (1 - a * q / c) * (1 - b * q / c))) *
        LimitingSearsThomae.limitingLeftTerm
          q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q m := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hEuler := finiteEulerPochhammer_ne_zero q h.1.1 m
  have hDsplit :
      Upstream.finiteQPoch (a * q / c) q (m + 1) =
        (1 - a * q / c) *
          Upstream.finiteQPoch (a * q ^ 2 / c) q m := by
    rw [finiteQPoch_succ_eq_first_mul_shift]
    congr 2
    ring
  have hEsplit :
      Upstream.finiteQPoch (b * q / c) q (m + 1) =
        (1 - b * q / c) *
          Upstream.finiteQPoch (b * q ^ 2 / c) q m := by
    rw [finiteQPoch_succ_eq_first_mul_shift]
    congr 2
    ring
  have hDProduct := hden.2.2.1 (m + 1)
  rw [hDsplit] at hDProduct
  have hDFactor : 1 - a * q / c ≠ 0 := left_ne_zero_of_mul hDProduct
  have hDShift : Upstream.finiteQPoch (a * q ^ 2 / c) q m ≠ 0 :=
    right_ne_zero_of_mul hDProduct
  have hEProduct := hden.2.2.2 (m + 1)
  rw [hEsplit] at hEProduct
  have hEFactor : 1 - b * q / c ≠ 0 := left_ne_zero_of_mul hEProduct
  have hEShift : Upstream.finiteQPoch (b * q ^ 2 / c) q m ≠ 0 :=
    right_ne_zero_of_mul hEProduct
  have hsourceDen :
      ((1 - a * q / c) * Upstream.finiteQPoch (a * q ^ 2 / c) q m) *
          ((1 - b * q / c) * Upstream.finiteQPoch (b * q ^ 2 / c) q m) ≠ 0 :=
    mul_ne_zero hDProduct hEProduct
  have hsearsDen :
      Upstream.finiteQPoch q q m *
          Upstream.finiteQPoch (a * q ^ 2 / c) q m *
          Upstream.finiteQPoch (b * q ^ 2 / c) q m ≠ 0 :=
    mul_ne_zero (mul_ne_zero hEuler hDShift) hEShift
  have hscalarDen :
      c * (1 - a * q / c) * (1 - b * q / c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc hDFactor) hEFactor
  have hratio :
      (a * q ^ 2 / c) * (b * q ^ 2 / c) /
          (q * (-q / c)) = -(a * b * q ^ 2 / c) := by
    field_simp [hc, hq0]
  have hchoose :
      Nat.choose (m + 2) 2 = Nat.choose m 2 + (2 * m + 1) := by
    rw [show m + 2 = (m + 1) + 1 by omega, choose_two_succ,
      choose_two_succ]
    omega
  have hqPower : q ^ (2 * m + 1) = q * (q ^ 2) ^ m := by
    rw [pow_add, pow_mul]
    simp
    ring
  have hratioPower :
      (a * b * q ^ 2 / c) ^ m =
        (a * b / c) ^ m * (q ^ 2) ^ m := by
    rw [show a * b * q ^ 2 / c = (a * b / c) * q ^ 2 by
      field_simp [hc], mul_pow]
  have hnegativeRatioPower :
      (-(a * b * q ^ 2 / c)) ^ m =
        (-1 : ℂ) ^ m * ((a * b / c) ^ m * (q ^ 2) ^ m) := by
    rw [neg_pow, hratioPower]
  have habPower :
      (a * b / c) ^ (m + 1) =
        (a * b / c) ^ m * (a * b / c) :=
    pow_succ _ m
  have hqChoose :
      q ^ Nat.choose (m + 2) 2 =
        q ^ Nat.choose m 2 * (q * (q ^ 2) ^ m) := by
    rw [hchoose, pow_add, hqPower]
  unfold secondTerm LimitingSearsThomae.limitingLeftTerm
  rw [hDsplit, hEsplit, hratio, habPower, hqChoose,
    hnegativeRatioPower]
  field_simp [ha, hb, hc, hq0, hEuler, hDFactor, hDShift,
    hEFactor, hEShift, hsourceDen, hsearsDen, hscalarDen]
  ring_nf
  have hsignEven : (-1 : ℂ) ^ (m * 2) = 1 := by
    rw [Nat.mul_comm, pow_mul]
    norm_num
  rw [hsignEven]
  ring

/-- The transformed term in the second Sears specialization is proportional
to the negative specialized `1ψ1` coefficient.  The proportionality is the
initial-factor quotient displayed in equation (3.3.18). -/
theorem negativeTerm_eq_scaledSecondLimitingRightTerm {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) (m : ℕ) :
    negativeTerm (c / a) (-q / a) q (-1 / b) m =
      (b * q * (1 + a) / (c * (1 - a * q / c))) *
        LimitingSearsThomae.limitingRightTerm
          q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q m := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hEuler := finiteEulerPochhammer_ne_zero q h.1.1 m
  have hnumSplit :
      Upstream.finiteQPoch (-a) q (m + 1) =
        (1 + a) * Upstream.finiteQPoch (-a * q) q m := by
    rw [finiteQPoch_succ_eq_first_mul_shift]
    ring_nf
  have hdenSplit :
      Upstream.finiteQPoch (a * q / c) q (m + 1) =
        (1 - a * q / c) *
          Upstream.finiteQPoch (a * q ^ 2 / c) q m := by
    rw [finiteQPoch_succ_eq_first_mul_shift]
    congr 2
    ring
  have hdenProduct := hden.2.2.1 (m + 1)
  rw [hdenSplit] at hdenProduct
  have hdenFactor : 1 - a * q / c ≠ 0 := left_ne_zero_of_mul hdenProduct
  have hdenShift : Upstream.finiteQPoch (a * q ^ 2 / c) q m ≠ 0 :=
    right_ne_zero_of_mul hdenProduct
  have hQB : q / (-q / a) = -a := by field_simp [ha, hq0]
  have hQA : q / (c / a) = a * q / c := by field_simp [ha, hc]
  have hratio : (-q / a) / ((c / a) * (-1 / b)) = b * q / c := by
    field_simp [ha, hb, hc, hq0]
  have hDB : (a * q ^ 2 / c) / (-q / c) = -a * q := by
    field_simp [hc, hq0]
  have hEA : (b * q ^ 2 / c) / q = b * q / c := by
    field_simp [hc, hq0]
  have hbqcPower :
      (b * q / c) ^ (m + 1) =
        (b * q / c) ^ m * (b * q / c) :=
    pow_succ _ m
  unfold negativeTerm LimitingSearsThomae.limitingRightTerm
  rw [hQB, hQA, hratio, hDB, hEA, hnumSplit, hdenSplit]
  rw [hbqcPower]
  field_simp [ha, hb, hc, hq0, hEuler, hdenFactor, hdenShift]

/-- The second Sears transformation itself: its left limiting series equals
`(1-bq/c)` times the transformed right series. -/
theorem secondLimitingLeft_eq_scaledRight {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    LimitingSearsThomae.limitingLeft
        q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q =
      (1 - b * q / c) *
        LimitingSearsThomae.limitingRight
          q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hB0 : -q / c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq0) hc
  have hD0 : a * q ^ 2 / c ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hq0)) hc
  have hE0 : b * q ^ 2 / c ≠ 0 :=
    div_ne_zero (mul_ne_zero hb (pow_ne_zero 2 hq0)) hc
  have hD : SearsThomae.DenominatorAdmissible (a * q ^ 2 / c) q := by
    intro n
    have hs := denominatorAdmissible_shift (a * q / c) q hden.2.2.1 n
    simpa only [show (a * q / c) * q = a * q ^ 2 / c by ring] using hs
  have hE : SearsThomae.DenominatorAdmissible (b * q ^ 2 / c) q := by
    intro n
    have hs := denominatorAdmissible_shift (b * q / c) q hden.2.2.2 n
    simpa only [show (b * q / c) * q = b * q ^ 2 / c by ring] using hs
  have hEAParam : (b * q ^ 2 / c) / q = b * q / c := by
    field_simp [hc, hq0]
  have hEA : ‖(b * q ^ 2 / c) / q‖ < 1 := by
    rw [hEAParam]
    exact norm_bq_div_c_lt_one h
  have hsears := LimitingSearsThomae.limitingSearsThomae_crossMultiplied
    q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q
      h.1.1 hq0 hq0 hB0 hD0 hE0 h.1.1 hEA hD hE
  rw [hEAParam] at hsears
  have hshift := qPochhammerInfinity_one_step (b * q / c) q h.1.1
  have hshiftParam : (b * q / c) * q = b * q ^ 2 / c := by ring
  rw [hshiftParam] at hshift
  have hPoch : qPochhammerInfinity (b * q ^ 2 / c) q ≠ 0 :=
    SearsThomae.infinitePochhammer_ne_zero
      (b * q ^ 2 / c) q h.1.1 hE
  rw [hshift] at hsears
  apply mul_left_cancel₀ hPoch
  calc
    qPochhammerInfinity (b * q ^ 2 / c) q *
          LimitingSearsThomae.limitingLeft
            q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q =
        (1 - b * q / c) * qPochhammerInfinity (b * q ^ 2 / c) q *
          LimitingSearsThomae.limitingRight
            q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q := hsears
    _ = qPochhammerInfinity (b * q ^ 2 / c) q *
          ((1 - b * q / c) *
            LimitingSearsThomae.limitingRight
              q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q) := by
      ring

/-- Equations (3.3.16) and (3.3.18) together: multiplication by
`1+a⁻¹` turns the second source series exactly into the negative half of the
specialized `1ψ1` series. -/
theorem scaledSecondSeries_eq_negativeSeries {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    (1 + a⁻¹) * secondSeries a b c q =
      negativeSeries (c / a) (-q / a) q (-1 / b) := by
  let L := LimitingSearsThomae.limitingLeft
    q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q
  let R := LimitingSearsThomae.limitingRight
    q (-q / c) (a * q ^ 2 / c) (b * q ^ 2 / c) q
  have hleft : secondSeries a b c q =
      (a * b * q /
        (c * (1 - a * q / c) * (1 - b * q / c))) * L := by
    unfold secondSeries L LimitingSearsThomae.limitingLeft
    rw [← tsum_mul_left]
    exact tsum_congr fun m => secondTerm_eq_scaledLimitingLeftTerm h hden m
  have hright : negativeSeries (c / a) (-q / a) q (-1 / b) =
      (b * q * (1 + a) / (c * (1 - a * q / c))) * R := by
    unfold negativeSeries R LimitingSearsThomae.limitingRight
    rw [← tsum_mul_left]
    exact tsum_congr fun m => negativeTerm_eq_scaledSecondLimitingRightTerm h hden m
  have htransform : L = (1 - b * q / c) * R := by
    exact secondLimitingLeft_eq_scaledRight h hden
  have ha := (parameter_ne_zero h).1
  have hc := (parameter_ne_zero h).2.2.1
  have hAProduct := hden.2.2.1 1
  have hBProduct := hden.2.2.2 1
  have hAFactor : 1 - a * q / c ≠ 0 := by
    simpa [Upstream.finiteQPoch] using hAProduct
  have hBFactor : 1 - b * q / c ≠ 0 := by
    simpa [Upstream.finiteQPoch] using hBProduct
  have hALinear : c - a * q ≠ 0 := by
    intro hz
    apply hAFactor
    field_simp [hc]
    simpa using hz
  have hBLinear : c - b * q ≠ 0 := by
    intro hz
    apply hBFactor
    field_simp [hc]
    simpa using hz
  rw [hleft, hright, htransform]
  calc
    (1 + a⁻¹) *
          (a * b * q /
              (c * (1 - a * q / c) * (1 - b * q / c)) *
            ((1 - b * q / c) * R)) =
        (1 + a⁻¹) *
          (a * b * q / (c * (1 - a * q / c)) * R) := by
      congr 1
      field_simp [hc, hAFactor, hBFactor, hALinear, hBLinear]
    _ = b * q * (1 + a) / (c * (1 - a * q / c)) * R := by
      field_simp [ha, hc, hAFactor]
      ring

/-! ## The specialized `1ψ1` product -/

/-- The corrected inequalities are precisely the analytic `1ψ1` annulus for
`(A,B,Q,z)=(c/a,-q/a,q,-1/b)`. -/
theorem specializedDomain {a b c q : ℂ}
    (h : correctedDomain a b c q) :
    RamanujanOnePsiOne.Domain (c / a) (-q / a) q (-1 / b) := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hratio : (-q / a) / ((c / a) * (-1 / b)) = b * q / c := by
    field_simp [ha, hb, hc, hq0]
  refine ⟨h.1.1, ?_, ?_, div_ne_zero hc ha,
    div_ne_zero (neg_ne_zero.mpr hq0) ha, hq0,
    div_ne_zero (by norm_num) hb⟩
  · rw [show -1 / b = -(1 / b) by ring, norm_neg]
    exact h.1.2.2.1
  · rw [hratio]
    exact norm_bq_div_c_lt_one h

/-- The first and third displayed denominator families are exactly those
required by the specialized `1ψ1` theorem. -/
theorem specializedDenominators {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    RamanujanOnePsiOne.DenominatorAdmissible (c / a) (-q / a) q := by
  have ha := (parameter_ne_zero h).1
  have hc := (parameter_ne_zero h).2.2.1
  constructor
  · exact hden.1
  · intro n
    have hparam : q / (c / a) = a * q / c := by field_simp [ha, hc]
    rw [hparam]
    exact hden.2.2.1 n

/-- Combining (3.3.15), (3.3.16), and (3.3.18) turns the complete source
left-hand side into `(1+b⁻¹)` times the bilateral `1ψ1` sum. -/
theorem sourceLeft_eq_scaledOnePsiOne {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    firstSeries a b c q +
        (1 + a⁻¹) * (1 + b⁻¹) * secondSeries a b c q =
      (1 + b⁻¹) *
        productValue (c / a) (-q / a) q (-1 / b) := by
  have hsum := onePsiOne (specializedDomain h)
    (specializedDenominators h hden)
  rw [firstSeries_eq_scaledPositive h hden]
  have hnegative := scaledSecondSeries_eq_negativeSeries h hden
  calc
    (1 + b⁻¹) * positiveSeries (c / a) (-q / a) q (-1 / b) +
          (1 + a⁻¹) * (1 + b⁻¹) * secondSeries a b c q =
        (1 + b⁻¹) *
          (positiveSeries (c / a) (-q / a) q (-1 / b) +
            negativeSeries (c / a) (-q / a) q (-1 / b)) := by
      rw [← hnegative]
      ring
    _ = (1 + b⁻¹) *
        productValue (c / a) (-q / a) q (-1 / b) := by rw [hsum]

/-- The extra factor `(1+b⁻¹)` removes the initial factor from
`(-1/b;q)_∞`, leaving exactly the four denominator products in (3.3.14). -/
theorem scaledProductValue_eq_sourceProduct {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    (1 + b⁻¹) * productValue (c / a) (-q / a) q (-1 / b) =
      sourceProduct a b c q := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hBA : (-q / a) / (c / a) = -q / c := by
    field_simp [ha, hc]
  have hAz : (c / a) * (-1 / b) = -(c / (a * b)) := by
    field_simp [ha, hb, hc]
  have hQAz : q / ((c / a) * (-1 / b)) = -(a * b * q / c) := by
    field_simp [ha, hb, hc]
  have hQA : q / (c / a) = a * q / c := by field_simp [ha, hc]
  have hBAz : (-q / a) / ((c / a) * (-1 / b)) = b * q / c := by
    field_simp [ha, hb, hc, hq0]
  have hshift := qPochhammerInfinity_one_step (-1 / b) q h.1.1
  have hshiftParam : (-1 / b) * q = -q / b := by field_simp [hb]
  rw [hshiftParam] at hshift
  have hInvB : qPochhammerInfinity (-1 / b) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-1 / b) q
      (by simpa [show -1 / b = -(1 / b) by ring] using h.1.2.2.1) h.1.1
  have hNegQB : qPochhammerInfinity (-q / b) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-q / b) q h.1.1 hden.2.1
  have hscalar : 1 - -1 / b ≠ 0 := by
    rw [hshift] at hInvB
    exact left_ne_zero_of_mul hInvB
  have hscalarEq : 1 + b⁻¹ = 1 - -1 / b := by
    field_simp [hb]
    ring
  let s : ℂ := 1 - -1 / b
  have hs : s ≠ 0 := by simpa [s] using hscalar
  have hAQC : qPochhammerInfinity (a * q / c) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * q / c) q h.1.1 hden.2.2.1
  have hBQC : qPochhammerInfinity (b * q / c) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (b * q / c) q h.1.1 hden.2.2.2
  have hNegQA : qPochhammerInfinity (-q / a) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-q / a) q h.1.1 hden.1
  have hsourceDen :
      qPochhammerInfinity (a * q / c) q *
          qPochhammerInfinity (b * q / c) q *
          qPochhammerInfinity (-q / a) q *
          qPochhammerInfinity (-q / b) q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hAQC hBQC) hNegQA) hNegQB
  have hdenEq :
      qPochhammerInfinity (-q / a) q *
          qPochhammerInfinity (a * q / c) q *
          ((1 - -1 / b) * qPochhammerInfinity (-q / b) q) *
          qPochhammerInfinity (b * q / c) q =
        (1 - -1 / b) *
          (qPochhammerInfinity (a * q / c) q *
            qPochhammerInfinity (b * q / c) q *
            qPochhammerInfinity (-q / a) q *
            qPochhammerInfinity (-q / b) q) := by
    ring
  unfold productValue sourceProduct
  rw [hBA, hQAz, hQA, hBAz, hAz, hshift]
  rw [hscalarEq]
  rw [hdenEq]
  let N := qPochhammerInfinity q q *
    qPochhammerInfinity (-q / c) q *
    qPochhammerInfinity (-(c / (a * b))) q *
    qPochhammerInfinity (-(a * b * q / c)) q
  let D := qPochhammerInfinity (a * q / c) q *
    qPochhammerInfinity (b * q / c) q *
    qPochhammerInfinity (-q / a) q *
    qPochhammerInfinity (-q / b) q
  have hD : D ≠ 0 := by simpa [D] using hsourceDen
  have hcancel : s * (N / (s * D)) = N / D := by
    field_simp [hs, hD]
  change s * (N / (s * D)) = _
  rw [hcancel]
  dsimp [N, D]
  ring

/-! ## Jacobi's product for the source theta series -/

/-- One paired source term is the sum of the nonnegative index `n` and the
negative index `-(n+1)` in `f(abq/c,c/(ab))`. -/
theorem thetaTerm_eq_pairedThetaTerms {a b c q : ℂ}
    (h : correctedDomain a b c q) (n : ℕ) :
    thetaTerm a b c q n =
      ramanujanThetaTerm (a * b * q / c) (c / (a * b)) (n : ℤ) +
      ramanujanThetaTerm (a * b * q / c) (c / (a * b))
        (-((n : ℤ) + 1)) := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hbase : (a * b * q / c) * (c / (a * b)) = q := by
    field_simp [ha, hb, hc]
  rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by omega,
    ramanujanThetaTerm_natCast, ramanujanThetaTerm_neg_natCast]
  unfold thetaTerm thetaNatTerm
  rw [hbase, choose_two_succ, forward_triangular_eq_choose_add,
    pow_add]
  have hfirst :
      (a * b * q / c) ^ n =
        (a ^ n * b ^ n / c ^ n) * q ^ n := by
    rw [div_pow, mul_pow, mul_pow]
    field_simp [pow_ne_zero n hc]
  have hsecond :
      (c / (a * b)) ^ (n + 1) =
        c ^ (n + 1) / (a ^ (n + 1) * b ^ (n + 1)) := by
    rw [div_pow, mul_pow]
  rw [hfirst, hsecond]
  ring

/-- The paired unilateral theta series in (3.3.13) is the full bilateral
Ramanujan theta function used in the book's first proof line. -/
theorem thetaSeries_eq_ramanujanTheta {a b c q : ℂ}
    (h : correctedDomain a b c q) :
    thetaSeries a b c q =
      ramanujanTheta (a * b * q / c) (c / (a * b)) := by
  let A : ℂ := a * b * q / c
  let B : ℂ := c / (a * b)
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hbase : A * B = q := by
    dsimp [A, B]
    field_simp [ha, hb, hc]
  have hs : ThetaSummable A B := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [hbase]
    exact h.1.1
  rw [ThetaSummable, summable_int_iff_summable_nat_and_neg] at hs
  have hneg : Summable
      (fun n : ℕ => ramanujanThetaTerm A B (-((n : ℤ) + 1))) := by
    simpa using (summable_nat_add_iff 1).2 hs.2
  have hsplit := tsum_of_nat_of_neg_add_one hs.1 hneg
  unfold thetaSeries ramanujanTheta
  rw [hsplit]
  calc
    (∑' n : ℕ, thetaTerm a b c q n) =
        ∑' n : ℕ,
          (ramanujanThetaTerm A B (n : ℤ) +
            ramanujanThetaTerm A B (-((n : ℤ) + 1))) := by
      apply tsum_congr
      intro n
      dsimp [A, B]
      exact thetaTerm_eq_pairedThetaTerms h n
    _ = (∑' n : ℕ, ramanujanThetaTerm A B (n : ℤ)) +
          ∑' n : ℕ, ramanujanThetaTerm A B (-((n : ℤ) + 1)) :=
      hs.1.tsum_add hneg

/-- Jacobi's triple product converts the source theta series into the three
infinite products displayed in (3.3.14). -/
theorem thetaSeries_eq_product {a b c q : ℂ}
    (h : correctedDomain a b c q) :
    thetaSeries a b c q =
      qPochhammerInfinity (-(a * b * q / c)) q *
        qPochhammerInfinity (-(c / (a * b))) q *
        qPochhammerInfinity q q := by
  have ha := (parameter_ne_zero h).1
  have hb := (parameter_ne_zero h).2.1
  have hc := (parameter_ne_zero h).2.2.1
  have hq0 := (parameter_ne_zero h).2.2.2
  have hA0 : a * b * q / c ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hq0) hc
  have hB0 : c / (a * b) ≠ 0 := div_ne_zero hc (mul_ne_zero ha hb)
  have hbase : (a * b * q / c) * (c / (a * b)) = q := by
    field_simp [ha, hb, hc]
  rw [thetaSeries_eq_ramanujanTheta h,
    ramanujanTheta_eq_thetaProduct
      (a * b * q / c) (c / (a * b)) hA0 hB0 (by simpa [hbase] using h.1.1)]
  unfold ramanujanThetaProduct
  rw [hbase]

/-- The literal right side of (3.3.13) is the product quotient (3.3.14). -/
theorem sourceRight_eq_sourceProduct {a b c q : ℂ}
    (h : correctedDomain a b c q) :
    sourceCoefficient a b c q * thetaSeries a b c q =
      sourceProduct a b c q := by
  rw [thetaSeries_eq_product h]
  unfold sourceCoefficient sourceProduct
  ring

/-! ## Completed corrected entry -/

/-- The source proof decomposes into four independently checked bridges:
the two limiting Sears transformations, the `1ψ1` product evaluation, and
Jacobi's product for the paired theta series. -/
theorem specializationBridges {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    firstSeries a b c q =
        (1 + b⁻¹) * positiveSeries (c / a) (-q / a) q (-1 / b) ∧
      (1 + a⁻¹) * secondSeries a b c q =
        negativeSeries (c / a) (-q / a) q (-1 / b) ∧
      thetaSeries a b c q =
        ramanujanTheta (a * b * q / c) (c / (a * b)) ∧
      (1 + b⁻¹) * productValue (c / a) (-q / a) q (-1 / b) =
        sourceProduct a b c q := by
  exact ⟨firstSeries_eq_scaledPositive h hden,
    scaledSecondSeries_eq_negativeSeries h hden,
    thetaSeries_eq_ramanujanTheta h,
    scaledProductValue_eq_sourceProduct h hden⟩

/-- Entry 3.3.5 on its corrected regular locus.  This is the literal equation
(3.3.13); only its defective printed domain has been strengthened. -/
theorem correctedIdentity {a b c q : ℂ}
    (h : correctedDomain a b c q)
    (hden : DenominatorAdmissible a b c q) :
    statement a b c q := by
  unfold statement
  calc
    firstSeries a b c q +
          (1 + a⁻¹) * (1 + b⁻¹) * secondSeries a b c q =
        (1 + b⁻¹) * productValue (c / a) (-q / a) q (-1 / b) :=
      sourceLeft_eq_scaledOnePsiOne h hden
    _ = sourceProduct a b c q := scaledProductValue_eq_sourceProduct h hden
    _ = sourceCoefficient a b c q * thetaSeries a b c q :=
      (sourceRight_eq_sourceProduct h).symm

end RNotes.PartII.Chapter03.Entry_3_3_5


