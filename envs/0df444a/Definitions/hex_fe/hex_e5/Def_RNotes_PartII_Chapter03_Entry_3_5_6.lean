-- Prove2me | Definitions.hex_fe.hex_e5.Def_RNotes_PartII_Chapter03_Entry_3_5_6
-- name    : RNotes_PartII_Chapter03_Entry_3_5_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:50:31.911161+00:00
-- url     : https://prove2.me/theorems/fee50fb1-6d0e-5ee7-8349-0c6d74af1efc
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_5_6
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_5_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 60 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_5_6 of the rnote repository at ff7e780a.

import Definitions.hex_aa.hex_9d.Def_RNotes_Foundation_LimitingBailey
import Definitions.hex_41.hex_94.Def_RNotes_PartII_Chapter03_Entry_3_5_5
import Definitions.hex_ca.hex_d1.Def_RNotes_PartII_Chapter03_Entry_3_5_6_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.5.6

Entry 3.5.6 (printed page 73, one-based full-book PDF page 82), equation
(3.5.17), is the third member of the Slater 80--82 group.  The printed proof
applies (1.2.1) with `h=2`,
`a=q^3/t`, and `c=-q^2`, lets `b` and `t` tend to zero, and multiplies by
`1/(1+q)`.  The formal proof supplies the resulting Heine bridge through
the equivalent Entry 1.4.12 specialization `a=q`, `b=-q`, `h=2`, then
certifies the two representations of Slater's identity 82.  Its final
product is equivalently the quintuple product at base `q^7` and parameter
`q⁻³`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_5_6

open RNotes
open Filter

/-! ## Source statement -/

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n) /
    (Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
      Upstream.finiteQPoch (-q) (q ^ 2) (n + 1))

noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- The middle series produced by the source's limiting (1.2.1) step and by
the equivalent Entry 1.4.12 specialization used in the formal proof. -/
noncomputable def heineTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (RNotesQseries.triangular n + n) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (q ^ 3) (q ^ 2) n)

noncomputable def heineSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, heineTerm q n

/-- The series on the far right before the factor `(-q;q)_∞⁻²`. -/
noncomputable def slaterTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n *
      q ^ (RNotesQseries.triangular n + n) /
    Upstream.finiteQPoch q q (2 * n + 1)

noncomputable def slaterSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, slaterTerm q n

/-- The quantity denoted by `S` in the source proof. -/
noncomputable def slaterValue (q : ℂ) : ℂ :=
  slaterSeries q / qPochhammerInfinity (-q) q ^ 2

noncomputable def thetaNumerator (q : ℂ) : ℂ :=
  ramanujanTheta (q ^ 5) (q ^ 16) -
    q * ramanujanTheta (q ^ 2) (q ^ 19)

noncomputable def thetaQuotient (q : ℂ) : ℂ :=
  thetaNumerator q / qPochhammerInfinity (q ^ 2) (q ^ 2)

noncomputable def firstStatement (q : ℂ) : Prop :=
  sourceSeries q = thetaQuotient q

noncomputable def productQuotient (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 7) (q ^ 7) *
      ramanujanTheta (-q) (-(q ^ 6)) /
    (qPochhammerInfinity (q ^ 2) (q ^ 2) *
      ramanujanTheta (q ^ 3) (q ^ 4))

noncomputable def secondStatement (q : ℂ) : Prop :=
  thetaQuotient q = productQuotient q

noncomputable def quintupleProduct (q : ℂ) : ℂ :=
  Upstream.quintupleTheoremProduct (q ^ 7) (q ^ 3)⁻¹

/-- Slater equation 82's second product representation, retained explicitly
because the source uses it before simplifying to the final theta quotient. -/
noncomputable def slaterSecondProduct (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 3) (q ^ 7) *
      qPochhammerInfinity (q ^ 4) (q ^ 7) *
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
      qPochhammerInfinity q (q ^ 14) *
      qPochhammerInfinity (q ^ 13) (q ^ 14) /
    qPochhammerInfinity (q ^ 2) (q ^ 2)

theorem norm_q_pow_lt_one (q : ℂ) (hq : chapterDomain q)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  exact Entry_3_5_5.norm_q_pow_lt_one q hq k hk

/-! ## An equivalent Entry 1.4.12 route to the printed limiting step -/

/-- The finite denominator change between the right Heine series and the
printed source series. -/
theorem finite_source_denominator (q : ℂ) (n : ℕ) :
    (1 + q) *
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          Upstream.finiteQPoch (-(q ^ 2)) q (2 * n)) =
      Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
        Upstream.finiteQPoch (-q) (q ^ 2) (n + 1) := by
  have hparity := Chapter01.Entry_1_4_6.finitePoch_even_odd
    (-(q ^ 2)) q n
  have hsign := Chapter01.Entry_1_5_3.finiteSignPair_split (q ^ 2) n
  have hshift := finiteQPoch_add (-q) (q ^ 2) 1 n
  have hfirst : Upstream.finiteQPoch (-q) (q ^ 2) 1 = 1 + q := by
    simp [Upstream.finiteQPoch]
  have hparam : -q * (q ^ 2) ^ 1 = -(q ^ 3) := by ring
  rw [show n + 1 = 1 + n by omega, hshift, hfirst, hparam,
    hparity] at ⊢
  have hneg : -(q ^ 2) * q = -(q ^ 3) := by ring
  have hpow : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [hpow] at hsign
  rw [hneg, hsign]
  ring

theorem specialized_heine_leftTerm (q : ℂ) (n : ℕ) :
    Chapter01.Entry_1_4_12.leftTerm q (-q) q 2 n = heineTerm q n := by
  rw [Chapter01.Entry_1_4_12.leftTerm, heineTerm]
  have hparam : -(-q) * q ^ 2 = q ^ 3 := by ring
  rw [hparam, ← pow_add, add_comm]

theorem specialized_heine_rightTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Chapter01.Entry_1_4_12.rightTerm q (-q) q 2 n =
      (1 + q) * sourceTerm q n := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hq4 := norm_q_pow_lt_one q hq 4 (by norm_num)
  have hright := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hfour := finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n
  have hneg := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-(q ^ 2)) q (by simpa using hq2) hq (2 * n)
  have hodd := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq2 (n + 1)
  have hplus : (1 + q : ℂ) ≠ 0 := by
    intro h
    have : q = -1 := by linear_combination h
    subst q
    norm_num [chapterDomain] at hq
  rw [Chapter01.Entry_1_4_12.rightTerm, sourceTerm,
    show (-q) ^ n * (q ^ 2) ^ RNotesQseries.triangular n =
        (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n) by
      rw [neg_pow, ← pow_mul, RNotesQseries.two_mul_triangular]
      rw [mul_assoc, ← pow_add]
      congr 2
      ring]
  have hden := finite_source_denominator q n
  rw [← hden]
  field_simp [hplus, hright, hfour, hneg, hodd]

theorem specialized_heine_leftSeries (q : ℂ) :
    Chapter01.Entry_1_4_12.leftSeries q (-q) q 2 = heineSeries q := by
  rw [Chapter01.Entry_1_4_12.leftSeries, heineSeries]
  exact tsum_congr (specialized_heine_leftTerm q)

theorem specialized_heine_rightSeries (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_12.rightSeries q (-q) q 2 =
      (1 + q) * sourceSeries q := by
  rw [Chapter01.Entry_1_4_12.rightSeries, sourceSeries, ← tsum_mul_left]
  exact tsum_congr (specialized_heine_rightTerm q hq)

theorem infinite_neg_shift (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) q =
      (1 + q) * qPochhammerInfinity (-(q ^ 2)) q := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (-q) q hq 1
  have hfirst : Upstream.finiteQPoch (-q) q 1 = 1 + q := by
    simp [Upstream.finiteQPoch]
  have hparam : -q * q ^ 1 = -(q ^ 2) := by ring
  rw [h, hfirst, hparam]

/-- The printed Heine equality, obtained formally from Entry 1.4.12 after
exact finite and infinite product shifts. -/
theorem heineSeries_bridge (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (q ^ 3) (q ^ 2) * heineSeries q =
      qPochhammerInfinity (-q) q * sourceSeries q := by
  have hsource : Chapter01.Entry_1_4_12.sourceDomain q (-q) q := by
    exact ⟨hq, hq, by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ⟩
  have hidentity := Chapter01.Entry_1_4_12.identity q (-q) q 2 hsource (by norm_num)
  rw [Chapter01.Entry_1_4_12.statement,
    specialized_heine_leftSeries q,
    specialized_heine_rightSeries q hq] at hidentity
  have hleft : -(-q) * q ^ 2 = q ^ 3 := by ring
  have hright : -q * q = -(q ^ 2) := by ring
  rw [hleft, hright] at hidentity
  rw [infinite_neg_shift q hq]
  calc
    qPochhammerInfinity (q ^ 3) (q ^ 2) * heineSeries q =
        qPochhammerInfinity (-(q ^ 2)) q * ((1 + q) * sourceSeries q) :=
      hidentity
    _ = (1 + q) * qPochhammerInfinity (-(q ^ 2)) q * sourceSeries q := by
      ring

/-- The product conversion from the intermediate Heine series to Slater 82
is termwise after the finite odd/even denominator identity. -/
theorem slaterSeries_eq_heineProducts (q : ℂ) (hq : chapterDomain q) :
    slaterSeries q =
      qPochhammerInfinity (q ^ 3) (q ^ 2) *
        qPochhammerInfinity (-q) q * heineSeries q := by
  have hqOne : (1 - q : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  have hreciprocal := Chapter01.Entry_1_5_3.reciprocalProduct q hq
  have hodd := Entry_3_5_5.infinite_odd_shift q hq
  have hproduct :
      qPochhammerInfinity (q ^ 3) (q ^ 2) *
          qPochhammerInfinity (-q) q = 1 / (1 - q) := by
    apply (eq_div_iff hqOne).2
    calc
      qPochhammerInfinity (q ^ 3) (q ^ 2) *
            qPochhammerInfinity (-q) q * (1 - q) =
          qPochhammerInfinity (-q) q *
            qPochhammerInfinity q (q ^ 2) := by rw [hodd]; ring
      _ = 1 := hreciprocal
  rw [slaterSeries, heineSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [heineTerm, slaterTerm, hproduct]
  have hden := Entry_3_5_5.finite_slater_denominator q n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hoddFinite := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ 3) (q ^ 2) (norm_q_pow_lt_one q hq 3 (by norm_num))
      (norm_q_pow_lt_one q hq 2 (by norm_num)) n
  have hneg := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq n
  have hall := finiteEulerPochhammer_ne_zero q hq (2 * n + 1)
  rw [← hden]
  field_simp [hqOne, hEuler, hoddFinite, hneg, hall]

/-- The source series is exactly the normalized Slater-82 series. -/
theorem sourceSeries_eq_slaterValue (q : ℂ) (hq : chapterDomain q) :
    sourceSeries q = slaterValue q := by
  have hneg := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq
  have hbridge := heineSeries_bridge q hq
  have hslater := slaterSeries_eq_heineProducts q hq
  rw [slaterValue]
  apply (eq_div_iff (pow_ne_zero 2 hneg)).2
  calc
    sourceSeries q * qPochhammerInfinity (-q) q ^ 2 =
        qPochhammerInfinity (-q) q *
          (qPochhammerInfinity (-q) q * sourceSeries q) := by ring
    _ = qPochhammerInfinity (-q) q *
          (qPochhammerInfinity (q ^ 3) (q ^ 2) * heineSeries q) := by
      rw [hbridge]
    _ = slaterSeries q := by rw [hslater]; ring

/-! ## Slater 82 from the finite A(4) Bailey pair -/

private noncomputable def a4Beta (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / Upstream.finiteQPoch (q ^ 2) q (2 * n)

private noncomputable def a4WeightedTerm (q : ℂ) (k : ℕ) : ℂ :=
  Foundation.LimitingBailey.weightedAlpha q
    (Entry_3_5_6_Finite.a4Alpha q) k

private theorem a4Exponent_zero (r : ℕ) :
    6 * r ^ 2 + 4 * r + RNotesQseries.triangular (3 * r) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular r + 16 * r := by
  cases r with
  | zero => norm_num [Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have ht := RNotesQseries.two_mul_triangular (3 * (r + 1))
      simp at hb ht ⊢
      nlinarith

private theorem a4Exponent_one_first (r : ℕ) :
    6 * r ^ 2 + 4 * r + RNotesQseries.triangular (3 * r + 1) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular r + 19 * r + 1 := by
  cases r with
  | zero => norm_num [Chapter01.Entry_1_6_1.backwardTriangular,
      RNotesQseries.triangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have ht := RNotesQseries.two_mul_triangular (3 * (r + 1) + 1)
      simp at hb ht ⊢
      nlinarith

private theorem a4Exponent_one_second (r : ℕ) :
    6 * r ^ 2 + 8 * r + 2 +
        RNotesQseries.triangular (3 * r + 1) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        2 * (r + 1) + 1 := by
  have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
  have ht := RNotesQseries.two_mul_triangular (3 * r + 1)
  simp at hb ht ⊢
  nlinarith

private theorem a4Exponent_two (r : ℕ) :
    6 * r ^ 2 + 8 * r + 2 +
        RNotesQseries.triangular (3 * r + 2) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        5 * (r + 1) := by
  have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
  have ht := RNotesQseries.two_mul_triangular (3 * r + 2)
  simp at hb ht ⊢
  nlinarith

private theorem theta_q5_q16_negNat (q : ℂ) (r : ℕ) :
    ramanujanThetaTerm (q ^ 5) (q ^ 16) (-(r : ℤ)) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 16 * r) := by
  rw [ramanujanThetaTerm_neg_natCast, thetaNatTerm,
    show q ^ 5 * q ^ 16 = q ^ 21 by ring,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem theta_q5_q16_posSucc (q : ℂ) (r : ℕ) :
    ramanujanThetaTerm (q ^ 5) (q ^ 16) ((r + 1 : ℕ) : ℤ) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        5 * (r + 1)) := by
  rw [ramanujanThetaTerm_natCast, thetaNatTerm,
    show q ^ 5 * q ^ 16 = q ^ 21 by ring,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem theta_q2_q19_negNat (q : ℂ) (r : ℕ) :
    q * ramanujanThetaTerm (q ^ 2) (q ^ 19) (-(r : ℤ)) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 19 * r + 1) := by
  rw [ramanujanThetaTerm_neg_natCast, thetaNatTerm,
    show q ^ 2 * q ^ 19 = q ^ 21 by ring,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem theta_q2_q19_posSucc (q : ℂ) (r : ℕ) :
    q * ramanujanThetaTerm (q ^ 2) (q ^ 19) ((r + 1 : ℕ) : ℤ) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        2 * (r + 1) + 1) := by
  rw [ramanujanThetaTerm_natCast, thetaNatTerm,
    show q ^ 2 * q ^ 19 = q ^ 21 by ring,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem a4Weighted_block (q : ℂ) (r : ℕ) :
    a4WeightedTerm q (3 * r) +
        a4WeightedTerm q (3 * r + 1) +
        a4WeightedTerm q (3 * r + 2) =
      ramanujanThetaTerm (q ^ 5) (q ^ 16) (-(r : ℤ)) +
        ramanujanThetaTerm (q ^ 5) (q ^ 16) ((r + 1 : ℕ) : ℤ) -
        q * ramanujanThetaTerm (q ^ 2) (q ^ 19) (-(r : ℤ)) -
        q * ramanujanThetaTerm (q ^ 2) (q ^ 19) ((r + 1 : ℕ) : ℤ) := by
  rw [theta_q5_q16_negNat, theta_q5_q16_posSucc,
    theta_q2_q19_negNat, theta_q2_q19_posSucc]
  simp only [a4WeightedTerm, Foundation.LimitingBailey.weightedAlpha,
    Entry_3_5_6_Finite.a4Alpha_three_mul,
    Entry_3_5_6_Finite.a4Alpha_three_mul_add_one,
    Entry_3_5_6_Finite.a4Alpha_three_mul_add_two,
    sub_mul, neg_mul, ← pow_add]
  rw [a4Exponent_zero, a4Exponent_one_first,
    a4Exponent_one_second, a4Exponent_two]
  ring

private theorem a4WeightedTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (a4WeightedTerm q) := by
  exact Foundation.LimitingBailey.weightedAlpha_summable q hq
    (Entry_3_5_6_Finite.a4Alpha q)
    (Entry_3_5_6_Finite.norm_a4Alpha_le_two q hq)

private theorem a4Weighted_tsum_blocks
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, a4WeightedTerm q k) =
      ∑' r : ℕ,
        (a4WeightedTerm q (3 * r) +
          a4WeightedTerm q (3 * r + 1) +
          a4WeightedTerm q (3 * r + 2)) := by
  let e : (ℕ × Fin 3) ≃ ℕ := (Nat.divModEquiv 3).symm
  have hw := a4WeightedTerm_summable q hq
  have hprod : Summable (fun p : ℕ × Fin 3 =>
      a4WeightedTerm q (p.1 * 3 + p.2)) := by
    simpa [e, Function.comp_def] using
      (e.summable_iff (f := a4WeightedTerm q)).mpr hw
  calc
    (∑' k : ℕ, a4WeightedTerm q k) =
        ∑' p : ℕ × Fin 3, a4WeightedTerm q (p.1 * 3 + p.2) := by
      simpa [e] using (e.tsum_eq (a4WeightedTerm q)).symm
    _ = ∑' r : ℕ, ∑' i : Fin 3,
          a4WeightedTerm q (r * 3 + i) := hprod.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro r
      rw [tsum_fintype, Fin.sum_univ_three]
      norm_num
      ring

private theorem tsum_int_neg_nonneg
    (f : ℤ → ℂ) (hf : Summable f) :
    (∑' r : ℕ, f (-(r : ℤ))) + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ)) =
      ∑' j : ℤ, f j := by
  have hnonnegative : Summable (fun r : ℕ => f (r : ℤ)) :=
    hf.comp_injective (fun _ _ h => by exact_mod_cast h)
  have hnegative : Summable (fun r : ℕ => f (-((r + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnegAll : Summable (fun r : ℕ => f (-(r : ℤ))) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hposShift : Summable (fun r : ℕ => f ((r + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnegSplit := hnegAll.sum_add_tsum_nat_add 1
  have hposSplit := hnonnegative.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, neg_zero] at hnegSplit hposSplit
  have hnegSplit' :
      f 0 + (∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ))) =
        ∑' r : ℕ, f (-(r : ℤ)) := by
    calc
      _ = f 0 + (∑' r : ℕ, f (-((r : ℤ) + 1))) := by congr 1
      _ = _ := hnegSplit
  have hposSplit' :
      f 0 + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ)) =
        ∑' r : ℕ, f (r : ℤ) := by
    calc
      _ = f 0 + (∑' r : ℕ, f ((r : ℤ) + 1)) := by congr 1
      _ = _ := hposSplit
  calc
    (∑' r : ℕ, f (-(r : ℤ))) + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ)) =
        (∑' r : ℕ, f (r : ℤ)) +
          ∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)) := by
      calc
        _ = (f 0 + (∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)))) +
            ∑' r : ℕ, f ((r + 1 : ℕ) : ℤ) := by rw [hnegSplit']
        _ = (f 0 + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ))) +
            ∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)) := by ring
        _ = _ := by rw [hposSplit']
    _ = ∑' j : ℤ,
          Int.rec (fun r : ℕ => f (r : ℤ))
            (fun r : ℕ => f (-((r + 1 : ℕ) : ℤ))) j :=
      (tsum_int_rec hnonnegative hnegative).symm
    _ = ∑' j : ℤ, f j := by
      apply tsum_congr
      intro j
      cases j <;> rfl

private theorem a4Weighted_tsum_eq_thetaNumerator
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, a4WeightedTerm q k) = thetaNumerator q := by
  have hq21 := norm_q_pow_lt_one q hq 21 (by norm_num)
  have htheta1 := thetaSummable_of_norm_mul_lt_one (q ^ 5) (q ^ 16)
    (by simpa [show q ^ 5 * q ^ 16 = q ^ 21 by ring] using hq21)
  have htheta2 := thetaSummable_of_norm_mul_lt_one (q ^ 2) (q ^ 19)
    (by simpa [show q ^ 2 * q ^ 19 = q ^ 21 by ring] using hq21)
  have h1neg : Summable (fun r : ℕ =>
      ramanujanThetaTerm (q ^ 5) (q ^ 16) (-(r : ℤ))) :=
    htheta1.comp_injective (fun _ _ h => by omega)
  have h1pos : Summable (fun r : ℕ =>
      ramanujanThetaTerm (q ^ 5) (q ^ 16) ((r + 1 : ℕ) : ℤ)) :=
    htheta1.comp_injective (fun _ _ h => by omega)
  have h2neg : Summable (fun r : ℕ =>
      q * ramanujanThetaTerm (q ^ 2) (q ^ 19) (-(r : ℤ))) :=
    (htheta2.comp_injective (fun _ _ h => by omega)).mul_left q
  have h2pos : Summable (fun r : ℕ =>
      q * ramanujanThetaTerm (q ^ 2) (q ^ 19) ((r + 1 : ℕ) : ℤ)) :=
    (htheta2.comp_injective (fun _ _ h => by omega)).mul_left q
  rw [a4Weighted_tsum_blocks q hq]
  calc
    _ = ∑' r : ℕ,
        ((ramanujanThetaTerm (q ^ 5) (q ^ 16) (-(r : ℤ)) +
            ramanujanThetaTerm (q ^ 5) (q ^ 16) ((r + 1 : ℕ) : ℤ)) -
          (q * ramanujanThetaTerm (q ^ 2) (q ^ 19) (-(r : ℤ)) +
            q * ramanujanThetaTerm (q ^ 2) (q ^ 19)
              ((r + 1 : ℕ) : ℤ))) := by
      apply tsum_congr
      intro r
      rw [a4Weighted_block]
      ring
    _ = ((∑' r : ℕ,
            ramanujanThetaTerm (q ^ 5) (q ^ 16) (-(r : ℤ))) +
          ∑' r : ℕ,
            ramanujanThetaTerm (q ^ 5) (q ^ 16) ((r + 1 : ℕ) : ℤ)) -
        ((∑' r : ℕ,
            q * ramanujanThetaTerm (q ^ 2) (q ^ 19) (-(r : ℤ))) +
          ∑' r : ℕ,
            q * ramanujanThetaTerm (q ^ 2) (q ^ 19)
              ((r + 1 : ℕ) : ℤ)) := by
      rw [(h1neg.add h1pos).tsum_sub (h2neg.add h2pos),
        h1neg.tsum_add h1pos, h2neg.tsum_add h2pos]
    _ = thetaNumerator q := by
      rw [thetaNumerator, ramanujanTheta,
        tsum_int_neg_nonneg (ramanujanThetaTerm (q ^ 5) (q ^ 16)) htheta1,
        tsum_mul_left, tsum_mul_left, ← mul_add,
        tsum_int_neg_nonneg (ramanujanThetaTerm (q ^ 2) (q ^ 19)) htheta2]
      rfl

/-- Removing the initial Euler factor from a finite product. -/
private theorem finite_euler_shift_two (q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch q q (m + 1) =
      (1 - q) * Upstream.finiteQPoch (q ^ 2) q m := by
  have h := finiteQPoch_add q q 1 m
  have hfirst : Upstream.finiteQPoch q q 1 = 1 - q := by
    simp [Upstream.finiteQPoch]
  have hparam : q * q ^ 1 = q ^ 2 := by ring
  rw [show m + 1 = 1 + m by omega, h, hfirst, hparam]

private theorem betaTerm_eq_slaterTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Foundation.LimitingBailey.betaTerm q (a4Beta q) n =
      (1 - q) * slaterTerm q n := by
  have hqOne : (1 - q : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  have htail :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq (2 * n)
  have hall := finiteEulerPochhammer_ne_zero q hq (2 * n + 1)
  have hshift := finite_euler_shift_two q (2 * n)
  rw [Foundation.LimitingBailey.betaTerm, a4Beta, slaterTerm,
    show 2 * n + 1 = 2 * n + 1 by rfl, hshift, pow_add]
  field_simp [hqOne, htail, hall]

private theorem betaSeries_eq_slaterSeries
    (q : ℂ) (hq : chapterDomain q) :
    (∑' n : ℕ, Foundation.LimitingBailey.betaTerm q (a4Beta q) n) =
      (1 - q) * slaterSeries q := by
  rw [slaterSeries, ← tsum_mul_left]
  exact tsum_congr (betaTerm_eq_slaterTerm q hq)

/-- Slater's identity 82, obtained from the finite A(4) pair by the
absolutely convergent limiting Bailey transform. -/
theorem slaterSeries_eq_thetaNumerator
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterSeries q =
      qPochhammerInfinity (-q) q / qPochhammerInfinity q q *
        thetaNumerator q := by
  have hraw := Foundation.LimitingBailey.limiting_identity
    q hq hq0 (Entry_3_5_6_Finite.a4Alpha q) (a4Beta q)
    (Entry_3_5_6_Finite.norm_a4Alpha_le_two q hq)
    (fun n => by
      simpa [a4Beta] using Entry_3_5_6_Finite.a4BaileyPair q hq n)
  rw [betaSeries_eq_slaterSeries q hq,
    show (∑' k : ℕ, Foundation.LimitingBailey.weightedAlpha q
        (Entry_3_5_6_Finite.a4Alpha q) k) = thetaNumerator q by
      simpa [a4WeightedTerm] using a4Weighted_tsum_eq_thetaNumerator q hq] at hraw
  have hqOne : (1 - q : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  have htail := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq 1
  have hsplit' :
      qPochhammerInfinity q q =
        (1 - q) * qPochhammerInfinity (q ^ 2) q := by
    simpa [Upstream.finiteQPoch, pow_two] using hsplit
  apply mul_left_cancel₀ hqOne
  rw [hraw, hsplit']
  field_simp [hqOne, htail]

theorem slaterValue_eq_thetaQuotient
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterValue q = thetaQuotient q := by
  have hneg := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq
  have hpos := qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hpair := qPochhammerInfinity_mul_neg q q hq
  rw [slaterValue, thetaQuotient,
    slaterSeries_eq_thetaNumerator q hq hq0, ← hpair]
  field_simp [hneg, hpos]

/-- At `q=0`, only the zeroth source summand survives. -/
theorem sourceSeries_zero : sourceSeries 0 = 1 := by
  rw [sourceSeries, tsum_eq_single 0]
  · simp [sourceTerm, Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexponent : 0 < n ^ 2 + 2 * n := by nlinarith
    simp [sourceTerm, zero_pow (Nat.ne_of_gt hexponent)]

theorem firstSourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    sourceSeries q = slaterValue q ∧
      slaterValue q = thetaQuotient q := by
  exact ⟨sourceSeries_eq_slaterValue q hq,
    slaterValue_eq_thetaQuotient q hq hq0⟩

theorem firstStatement_proof (q : ℂ) (hq : chapterDomain q) :
    firstStatement q := by
  by_cases hq0 : q = 0
  · subst q
    rw [firstStatement, sourceSeries_zero, thetaQuotient]
    simp [thetaNumerator, ramanujanTheta_right_zero,
      Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  · rw [firstStatement, sourceSeries_eq_slaterValue q hq,
      slaterValue_eq_thetaQuotient q hq hq0]

/-! ## The quintuple-product specialization -/

/-- The one-step theta shift needed to remove the negative parameter in the
Entry 1.2.1 specialization. -/
theorem theta_shift_qinv2_q23
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    q ^ 2 * ramanujanTheta (q ^ 2)⁻¹ (q ^ 23) =
      ramanujanTheta (q ^ 2) (q ^ 19) := by
  have hq21 := norm_q_pow_lt_one q hq 21 (by norm_num)
  have hleft := ramanujanTheta_eq_thetaProduct
    (q ^ 2)⁻¹ (q ^ 23)
    (inv_ne_zero (pow_ne_zero 2 hq0)) (pow_ne_zero 23 hq0) (by
      convert hq21 using 1 <;> (try rfl) <;> field_simp [hq0])
  have hright := ramanujanTheta_eq_thetaProduct
    (q ^ 2) (q ^ 19)
    (pow_ne_zero 2 hq0) (pow_ne_zero 19 hq0) (by
      simpa [show q ^ 2 * q ^ 19 = q ^ 21 by ring] using hq21)
  have hstepInv := qPochhammerInfinity_one_step
    (-((q ^ 2)⁻¹)) (q ^ 21) hq21
  have hstepQ := qPochhammerInfinity_one_step
    (-(q ^ 2)) (q ^ 21) hq21
  rw [hleft, hright]
  unfold ramanujanThetaProduct
  rw [show (q ^ 2)⁻¹ * q ^ 23 = q ^ 21 by field_simp [hq0],
    show q ^ 2 * q ^ 19 = q ^ 21 by ring]
  rw [show (-((q ^ 2)⁻¹)) * q ^ 21 = -(q ^ 19) by
      field_simp [hq0]] at hstepInv
  rw [show (-(q ^ 2)) * q ^ 21 = -(q ^ 23) by ring] at hstepQ
  rw [hstepInv, hstepQ]
  field_simp [hq0]
  ring

theorem thetaNumerator_eq_quintupleSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    thetaNumerator q =
      Upstream.quintupleTheoremSeries (q ^ 7) (q ^ 3)⁻¹ := by
  let lambda : ℂ := -((q ^ 2)⁻¹)
  let x : ℂ := -(q ^ 3)
  have hlambda : lambda ≠ 0 := by
    dsimp [lambda]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hq0))
  have hx : x ≠ 0 := by
    dsimp [x]
    exact neg_ne_zero.mpr (pow_ne_zero 3 hq0)
  have hbase : lambda * x ^ 3 = q ^ 7 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hparameter : -x⁻¹ = (q ^ 3)⁻¹ := by
    dsimp [x]
    field_simp [hq0]
  have hfirstA : -(lambda ^ 2 * x ^ 3) = q ^ 5 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hfirstB : -(lambda * x ^ 6) = q ^ 16 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hsecondA : -lambda = (q ^ 2)⁻¹ := by
    dsimp [lambda]
    ring
  have hsecondB : -(lambda ^ 2 * x ^ 9) = q ^ 23 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hsub :=
    PartI.Chapter01.Entry_1_2_1.quintupleTheoremSeries_substitution
      lambda x hlambda hx (by
        rw [PartI.Chapter01.Entry_1_2_1.sourceDomain, hbase]
        exact norm_q_pow_lt_one q hq 7 (by norm_num))
  rw [hbase, hparameter] at hsub
  have hshift := theta_shift_qinv2_q23 q hq hq0
  have hsecond :
      -(q ^ 3) * ramanujanTheta (q ^ 2)⁻¹ (q ^ 23) =
        -q * ramanujanTheta (q ^ 2) (q ^ 19) := by
    calc
      -(q ^ 3) * ramanujanTheta (q ^ 2)⁻¹ (q ^ 23) =
          -q * (q ^ 2 * ramanujanTheta (q ^ 2)⁻¹ (q ^ 23)) := by ring
      _ = _ := by rw [hshift]
  rw [thetaNumerator, hsub]
  unfold PartI.Chapter01.Entry_1_2_1.lhs
  rw [hfirstA, hfirstB, hsecondA, hsecondB]
  change ramanujanTheta (q ^ 5) (q ^ 16) -
      q * ramanujanTheta (q ^ 2) (q ^ 19) =
    ramanujanTheta (q ^ 5) (q ^ 16) +
      (-(q ^ 3)) * ramanujanTheta (q ^ 2)⁻¹ (q ^ 23)
  rw [hsecond]
  ring

theorem thetaNumerator_eq_quintupleProduct
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    thetaNumerator q = quintupleProduct q := by
  rw [thetaNumerator_eq_quintupleSeries q hq hq0, quintupleProduct]
  exact (Upstream.quintupleTheorem_identity
    (q ^ 7) (q ^ 3)⁻¹
    (norm_q_pow_lt_one q hq 7 (by norm_num))
    (pow_ne_zero 7 hq0)
    (inv_ne_zero (pow_ne_zero 3 hq0))).symm

theorem quintupleProduct_formula
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        qPochhammerInfinity (q ^ 4) (q ^ 7) *
        qPochhammerInfinity (q ^ 3) (q ^ 7) *
        qPochhammerInfinity q (q ^ 14) *
        qPochhammerInfinity (q ^ 13) (q ^ 14) := by
  have hproduct := Upstream.quintupleTheoremProduct_eq_qPochhammer
    (q ^ 7) (q ^ 3)⁻¹ (norm_q_pow_lt_one q hq 7 (by norm_num))
  have hzq : (q ^ 3)⁻¹ * q ^ 7 = q ^ 4 := by field_simp [hq0]
  have hzinv : ((q ^ 3)⁻¹ : ℂ)⁻¹ = q ^ 3 := inv_inv (q ^ 3)
  have hzsq : ((q ^ 3)⁻¹ : ℂ) ^ 2 * q ^ 7 = q := by
    field_simp [hq0]
  have hzinvsq : (((q ^ 3)⁻¹ : ℂ)⁻¹) ^ 2 * q ^ 7 = q ^ 13 := by
    rw [hzinv]
    ring
  have hbase : (q ^ 7) ^ 2 = q ^ 14 := by ring
  rw [quintupleProduct, hproduct, hzq, hzinvsq, hzinv, hzsq, hbase]

/-- The second representation of `S` in Slater's equation 82, retained
exactly as it appears in the source proof. -/
theorem slaterValue_eq_secondProduct
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterValue q = slaterSecondProduct q := by
  have hneg := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq
  have hpos := qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hpair := qPochhammerInfinity_mul_neg q q hq
  rw [slaterValue, slaterSecondProduct,
    slaterSeries_eq_thetaNumerator q hq hq0,
    thetaNumerator_eq_quintupleProduct q hq hq0,
    quintupleProduct_formula q hq hq0, ← hpair]
  field_simp [hneg, hpos]

theorem thetaProduct_q3_q4
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (q ^ 3) (q ^ 4) =
      qPochhammerInfinity (-(q ^ 3)) (q ^ 7) *
        qPochhammerInfinity (-(q ^ 4)) (q ^ 7) *
        qPochhammerInfinity (q ^ 7) (q ^ 7) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  rw [ramanujanTheta_eq_thetaProduct (q ^ 3) (q ^ 4)
    (pow_ne_zero 3 hq0) (pow_ne_zero 4 hq0)
    (by simpa [show q ^ 3 * q ^ 4 = q ^ 7 by ring] using hq7)]
  simp [ramanujanThetaProduct, show q ^ 3 * q ^ 4 = q ^ 7 by ring]

theorem thetaProduct_neg_q_neg_q6
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-q) (-(q ^ 6)) =
      qPochhammerInfinity q (q ^ 7) *
        qPochhammerInfinity (q ^ 6) (q ^ 7) *
        qPochhammerInfinity (q ^ 7) (q ^ 7) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  rw [ramanujanTheta_eq_thetaProduct (-q) (-(q ^ 6))
    (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr (pow_ne_zero 6 hq0))
    (by simpa [show (-q) * (-(q ^ 6)) = q ^ 7 by ring] using hq7)]
  simp [ramanujanThetaProduct,
    show (-q) * (-(q ^ 6)) = q ^ 7 by ring]

theorem quintupleProduct_mul_theta
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q * ramanujanTheta (q ^ 3) (q ^ 4) =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        ramanujanTheta (-q) (-(q ^ 6)) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  have hpair3 := qPochhammerInfinity_mul_neg (q ^ 3) (q ^ 7) hq7
  have hpair4 := qPochhammerInfinity_mul_neg (q ^ 4) (q ^ 7) hq7
  have hsplit1 := qPochhammerInfinity_even_odd q (q ^ 7) hq7
  have hsplit6 := qPochhammerInfinity_even_odd (q ^ 6) (q ^ 7) hq7
  have hbase : (q ^ 7) ^ 2 = q ^ 14 := by ring
  have hpair3' :
      qPochhammerInfinity (q ^ 3) (q ^ 7) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 7) =
        qPochhammerInfinity (q ^ 6) (q ^ 14) := by
    simpa [hbase, show (q ^ 3) ^ 2 = q ^ 6 by ring] using hpair3
  have hpair4' :
      qPochhammerInfinity (q ^ 4) (q ^ 7) *
          qPochhammerInfinity (-(q ^ 4)) (q ^ 7) =
        qPochhammerInfinity (q ^ 8) (q ^ 14) := by
    simpa [hbase, show (q ^ 4) ^ 2 = q ^ 8 by ring] using hpair4
  have hsplit1' :
      qPochhammerInfinity q (q ^ 7) =
        qPochhammerInfinity q (q ^ 14) *
          qPochhammerInfinity (q ^ 8) (q ^ 14) := by
    simpa [hbase, show q * q ^ 7 = q ^ 8 by ring] using hsplit1
  have hsplit6' :
      qPochhammerInfinity (q ^ 6) (q ^ 7) =
        qPochhammerInfinity (q ^ 6) (q ^ 14) *
          qPochhammerInfinity (q ^ 13) (q ^ 14) := by
    simpa [hbase, show q ^ 6 * q ^ 7 = q ^ 13 by ring] using hsplit6
  rw [quintupleProduct_formula q hq hq0,
    thetaProduct_q3_q4 q hq hq0,
    thetaProduct_neg_q_neg_q6 q hq hq0]
  calc
    _ = qPochhammerInfinity (q ^ 7) (q ^ 7) ^ 2 *
          (qPochhammerInfinity (q ^ 3) (q ^ 7) *
            qPochhammerInfinity (-(q ^ 3)) (q ^ 7)) *
          (qPochhammerInfinity (q ^ 4) (q ^ 7) *
            qPochhammerInfinity (-(q ^ 4)) (q ^ 7)) *
          qPochhammerInfinity q (q ^ 14) *
          qPochhammerInfinity (q ^ 13) (q ^ 14) := by ring
    _ = qPochhammerInfinity (q ^ 7) (q ^ 7) ^ 2 *
          qPochhammerInfinity (q ^ 6) (q ^ 14) *
          qPochhammerInfinity (q ^ 8) (q ^ 14) *
          qPochhammerInfinity q (q ^ 14) *
          qPochhammerInfinity (q ^ 13) (q ^ 14) := by
      rw [hpair3', hpair4']
    _ = _ := by rw [hsplit1', hsplit6']; ring

theorem theta_q3_q4_ne_zero (q : ℂ) (hq : chapterDomain q) :
    ramanujanTheta (q ^ 3) (q ^ 4) ≠ 0 := by
  by_cases hq0 : q = 0
  · subst q
    rw [show (0 : ℂ) ^ 4 = 0 by norm_num, ramanujanTheta_right_zero]
    norm_num
  · have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
    rw [thetaProduct_q3_q4 q hq hq0]
    exact mul_ne_zero
      (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-(q ^ 3)) (q ^ 7)
          (by simpa using norm_q_pow_lt_one q hq 3 (by norm_num)) hq7)
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-(q ^ 4)) (q ^ 7)
          (by simpa using norm_q_pow_lt_one q hq 4 (by norm_num)) hq7))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 7) (q ^ 7) hq7 hq7)

theorem thetaNumerator_mul_theta
    (q : ℂ) (hq : chapterDomain q) :
    thetaNumerator q * ramanujanTheta (q ^ 3) (q ^ 4) =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        ramanujanTheta (-q) (-(q ^ 6)) := by
  by_cases hq0 : q = 0
  · subst q
    simp [thetaNumerator, ramanujanTheta_right_zero,
      Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  · rw [thetaNumerator_eq_quintupleProduct q hq hq0]
    exact quintupleProduct_mul_theta q hq hq0

theorem secondSourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterValue q = slaterSecondProduct q ∧
      thetaNumerator q * ramanujanTheta (q ^ 3) (q ^ 4) =
        qPochhammerInfinity (q ^ 7) (q ^ 7) *
          ramanujanTheta (-q) (-(q ^ 6)) := by
  exact ⟨slaterValue_eq_secondProduct q hq hq0,
    thetaNumerator_mul_theta q hq⟩

theorem secondStatement_proof (q : ℂ) (hq : chapterDomain q) :
    secondStatement q := by
  rw [secondStatement, thetaQuotient, productQuotient]
  have htheta := theta_q3_q4_ne_zero q hq
  field_simp [htheta]
  rw [thetaNumerator_mul_theta q hq]

end RNotes.PartII.Chapter03.Entry_3_5_6


