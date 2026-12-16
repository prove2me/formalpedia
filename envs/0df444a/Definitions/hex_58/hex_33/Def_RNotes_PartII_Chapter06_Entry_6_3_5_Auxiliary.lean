-- Prove2me | Definitions.hex_58.hex_33.Def_RNotes_PartII_Chapter06_Entry_6_3_5_Auxiliary
-- name    : RNotes_PartII_Chapter06_Entry_6_3_5_Auxiliary
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:59:46.992055+00:00
-- url     : https://prove2.me/theorems/5833cf31-b6b7-5feb-9e1f-809a25288569
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_5_Auxiliary
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 29 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary of the rnote repository at ff7e780a.

import Definitions.hex_f5.hex_e2.Def_RNotes_PartII_Chapter06_Entry_6_3_1_Fubini
import Definitions.hex_f7.hex_26.Def_RNotes_PartII_Chapter01_Entry_1_7_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Denominator-free decomposition for Entry 6.3.5

The source derives Entry 6.3.5 by splitting a specialization of the
parity-Heine double series into even and odd columns.  Its intermediate and
final quotient series have removable poles in the free parameter.  This file
keeps the already-audited Fubini/parity split but evaluates both column
families after the relevant infinite products have absorbed their finite
denominators.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary

open RNotes
open scoped BigOperators Topology

noncomputable section

abbrev squaredBase (q : ℂ) : ℂ := q ^ 2

noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) (squaredBase q) n * q ^ n /
    Upstream.finiteQPoch (-q) q n

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

noncomputable def thetaTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ n * q ^ (n * (n + 1))

noncomputable def thetaSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, thetaTerm a q n

noncomputable def qOddProduct (q : ℂ) : ℂ :=
  qPochhammerInfinity q (squaredBase q)

noncomputable def auxContinuedTerm (a q : ℂ) (n : ℕ) : ℂ :=
  thetaTerm a q n *
    qPochhammerInfinity
      ((a * q) * squaredBase q ^ (n + 1)) (squaredBase q)

noncomputable def auxContinuedSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, auxContinuedTerm a q n

def correctedStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    2 * thetaSeries a q - qOddProduct q * auxContinuedSeries a q

theorem squaredBase_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) :
    ‖squaredBase q‖ < 1 := by
  exact Chapter01.Entry_1_4_14.norm_q_sq_lt_one q hq

theorem thetaTerm_eq_secondLeftTerm (a q : ℂ) (n : ℕ) :
    thetaTerm a q n =
      Chapter01.Entry_1_7_1.secondLeftTerm a (squaredBase q) n := by
  unfold thetaTerm Chapter01.Entry_1_7_1.secondLeftTerm squaredBase
  have hpower : (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n * (n + 1)) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
  rw [neg_pow, hpower]
  ring

theorem parityLeftTerm_eq_leftTerm
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Chapter01.ParityHeine.leftTerm (a * q) q 0 q q n =
      leftTerm a q n := by
  have hEuler := Chapter01.Entry_1_4_2.finite_euler_mul_neg q n
  have hneg : Upstream.finiteQPoch (-q) q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq n
  have hQden : Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (squaredBase_norm_lt_one q hq) n
  have hzero : Upstream.finiteQPoch 0 q n = 1 := by
    simpa using Entry_6_3_1.finiteQPoch_zero q n
  unfold Chapter01.ParityHeine.leftTerm leftTerm squaredBase
  rw [hzero]
  field_simp [hneg, hQden]
  linear_combination
    (Upstream.finiteQPoch (a * q) (q ^ 2) n * q ^ n) * hEuler

theorem parityLeftSeries_eq_leftSeries
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Chapter01.ParityHeine.leftSeries (a * q) q 0 q q =
      leftSeries a q := by
  unfold Chapter01.ParityHeine.leftSeries leftSeries
  exact tsum_congr (parityLeftTerm_eq_leftTerm a q hq)

theorem finiteEuler_odd_split (q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch q q (2 * m + 1) =
      Upstream.finiteQPoch q (squaredBase q) (m + 1) *
        Upstream.finiteQPoch (squaredBase q) (squaredBase q) m := by
  rw [show 2 * m + 1 = (2 * m) + 1 by omega,
    Upstream.finiteQPoch_succ,
    Chapter01.Entry_1_4_2.finite_euler_even_odd,
    Upstream.finiteQPoch_succ]
  have hpow : q * (squaredBase q) ^ m = q * q ^ (2 * m) := by
    unfold squaredBase
    rw [← pow_mul]
  rw [hpow]
  ring

theorem evenColumn_product_bridge
    (a q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammerInfinity q q *
        (∑' n : ℕ, Chapter01.ParityHeine.doubleTerm
          (a * q) q 0 q q n (2 * m)) =
      Entry_6_3_1_Fubini.leftCorrectedTerm
        (-1) (-a) (squaredBase q) m := by
  rw [Chapter01.ParityHeine.column_eq]
  have hQ := squaredBase_norm_lt_one q hq
  have harg : ‖q * squaredBase q ^ m‖ < 1 := by
    exact Chapter01.Heine.norm_mul_sq_pow_lt_one q q hq hq m
  have hseries := qBinomialTheorem_crossMultiplied
    (a * q) (squaredBase q) (q * squaredBase q ^ m) hQ harg
  have hparity := qPochhammerInfinity_even_odd q q hq
  have hsplitq := qPochhammerInfinity_eq_finite_mul_shift
    q (squaredBase q) hQ m
  have hsplitQ := qPochhammerInfinity_eq_finite_mul_shift
    (squaredBase q) (squaredBase q) hQ m
  have hfinite := Chapter01.Entry_1_4_2.finite_euler_even_odd q m
  have hdenq := finiteQPoch_ne_zero_of_norm_lt_one
    q (squaredBase q) hq hQ m
  have hdenQ := finiteEulerPochhammer_ne_zero (squaredBase q) hQ m
  have hpow : q ^ (2 * m) = squaredBase q ^ m := by
    unfold squaredBase
    rw [← pow_mul]
  have hparameter : (a * q) * (q * squaredBase q ^ m) =
      a * squaredBase q ^ (m + 1) := by
    rw [pow_succ]
    unfold squaredBase
    ring
  rw [hparameter] at hseries
  rw [hparity]
  rw [show q * q = squaredBase q by simp [squaredBase, pow_two]]
  rw [hsplitq, hsplitQ]
  unfold qBinomialTerm
    qBinomialCoefficient Entry_6_3_1_Fubini.leftCorrectedTerm
    Entry_6_3_1_Coefficients.shiftedTail
  rw [zero_div, Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
    hfinite, hpow]
  have htailOne : -(-1 : ℂ) * squaredBase q * squaredBase q ^ m =
      squaredBase q ^ (m + 1) := by rw [pow_succ]; ring
  have htailA : -(-a) * squaredBase q * squaredBase q ^ m =
      a * squaredBase q ^ (m + 1) := by rw [pow_succ]; ring
  have htailQ : squaredBase q * squaredBase q ^ m =
      squaredBase q ^ (m + 1) := by rw [pow_succ]; ring
  rw [htailOne, htailA, htailQ]
  field_simp [hdenq, hdenQ]
  rw [show q * a = a * q by ring,
    show squaredBase q ^ (m + 1) * a =
      a * squaredBase q ^ (m + 1) by ring]
  linear_combination
    (squaredBase q ^ m *
      qPochhammerInfinity (squaredBase q ^ (m + 1)) (squaredBase q)) *
        hseries

theorem oddColumn_product_bridge
    (a q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    qPochhammerInfinity q q *
        (∑' n : ℕ, Chapter01.ParityHeine.doubleTerm
          (a * q) q 0 q q n (2 * m + 1)) =
      q * Entry_6_3_1_Fubini.leftCorrectedTerm
        (-q) (-a * q) (squaredBase q) m := by
  rw [Chapter01.ParityHeine.column_eq]
  have hQ := squaredBase_norm_lt_one q hq
  have harg : ‖squaredBase q ^ (m + 1)‖ < 1 := by
    have hp : ‖squaredBase q‖ ^ (m + 1) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    simpa only [norm_pow] using hp
  have hseries := qBinomialTheorem_crossMultiplied
    (a * q) (squaredBase q) (squaredBase q ^ (m + 1)) hQ harg
  have hparity := qPochhammerInfinity_even_odd q q hq
  have hsplitq := qPochhammerInfinity_eq_finite_mul_shift
    q (squaredBase q) hQ (m + 1)
  have hsplitQ := qPochhammerInfinity_eq_finite_mul_shift
    (squaredBase q) (squaredBase q) hQ m
  have hfinite := finiteEuler_odd_split q m
  have hdenq := finiteQPoch_ne_zero_of_norm_lt_one
    q (squaredBase q) hq hQ (m + 1)
  have hdenQ := finiteEulerPochhammer_ne_zero (squaredBase q) hQ m
  have hpow : q ^ (2 * m + 1) = q * squaredBase q ^ m := by
    rw [pow_add]
    unfold squaredBase
    rw [← pow_mul]
    ring
  have hparameter : (a * q) * squaredBase q ^ (m + 1) =
      a * q * squaredBase q ^ (m + 1) := by ring
  rw [hparameter] at hseries
  rw [hparity]
  rw [show q * q = squaredBase q by simp [squaredBase, pow_two]]
  rw [hsplitq, hsplitQ]
  unfold qBinomialTerm
    qBinomialCoefficient Entry_6_3_1_Fubini.leftCorrectedTerm
    Entry_6_3_1_Coefficients.shiftedTail
  rw [zero_div, Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
    hfinite, hpow]
  have htailq : -(-q) * squaredBase q * squaredBase q ^ m =
      q * squaredBase q ^ (m + 1) := by rw [pow_succ]; ring
  have htailA : -(-a * q) * squaredBase q * squaredBase q ^ m =
      a * q * squaredBase q ^ (m + 1) := by rw [pow_succ]; ring
  have htailQ : squaredBase q * squaredBase q ^ m =
      squaredBase q ^ (m + 1) := by rw [pow_succ]; ring
  have hargPow : q * (q * squaredBase q ^ m) =
      squaredBase q ^ (m + 1) := by
    rw [pow_succ]
    unfold squaredBase
    ring
  rw [htailq, htailA, htailQ, hargPow]
  field_simp [hdenq, hdenQ]
  rw [show q * a = a * q by ring,
    show q * squaredBase q ^ (m + 1) * a =
      a * q * squaredBase q ^ (m + 1) by ring]
  linear_combination
    (q * squaredBase q ^ m *
      qPochhammerInfinity
        (q * squaredBase q ^ (m + 1)) (squaredBase q)) * hseries

theorem evenColumns_product_bridge
    (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q *
        (∑' m : ℕ, ∑' n : ℕ, Chapter01.ParityHeine.doubleTerm
          (a * q) q 0 q q n (2 * m)) =
      Entry_6_3_1_Fubini.leftCorrectedSeries
        (-1) (-a) (squaredBase q) := by
  rw [Entry_6_3_1_Fubini.leftCorrectedSeries, ← tsum_mul_left]
  exact tsum_congr (evenColumn_product_bridge a q hq)

theorem oddColumns_product_bridge
    (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q *
        (∑' m : ℕ, ∑' n : ℕ, Chapter01.ParityHeine.doubleTerm
          (a * q) q 0 q q n (2 * m + 1)) =
      q * Entry_6_3_1_Fubini.leftCorrectedSeries
        (-q) (-a * q) (squaredBase q) := by
  rw [Entry_6_3_1_Fubini.leftCorrectedSeries, ← tsum_mul_left,
    ← tsum_mul_left]
  exact tsum_congr (oddColumn_product_bridge a q hq)

theorem leftSeries_eq_correctedBranches
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    leftSeries a q =
      Entry_6_3_1_Fubini.leftCorrectedSeries
          (-1) (-a) (squaredBase q) +
        q * Entry_6_3_1_Fubini.leftCorrectedSeries
          (-q) (-a * q) (squaredBase q) := by
  have hzeroProduct : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  have hleft := Chapter01.ParityHeine.left_product_eq_double_sum
    (a * q) q 0 q q hq hq hq0
      (Chapter01.Entry_1_7_1.zero_denominatorAdmissible q)
  have hcomm := Chapter01.ParityHeine.double_sum_comm
    (a * q) q 0 q q hq hq hq
  have hsplit := Chapter01.ParityHeine.columns_eq_even_add_odd
    (a * q) q 0 q q hq hq hq
  calc
    leftSeries a q =
        Chapter01.ParityHeine.leftSeries (a * q) q 0 q q :=
      (parityLeftSeries_eq_leftSeries a q hq).symm
    _ = qPochhammerInfinity q q *
        (∑' n : ℕ, ∑' m : ℕ,
          Chapter01.ParityHeine.doubleTerm (a * q) q 0 q q n m) := by
      simpa [hzeroProduct] using hleft
    _ = qPochhammerInfinity q q *
        (∑' m : ℕ, ∑' n : ℕ,
          Chapter01.ParityHeine.doubleTerm (a * q) q 0 q q n m) := by
      rw [hcomm]
    _ = qPochhammerInfinity q q *
          (∑' m : ℕ, ∑' n : ℕ,
            Chapter01.ParityHeine.doubleTerm
              (a * q) q 0 q q n (2 * m)) +
        qPochhammerInfinity q q *
          (∑' m : ℕ, ∑' n : ℕ,
            Chapter01.ParityHeine.doubleTerm
              (a * q) q 0 q q n (2 * m + 1)) := by
      rw [hsplit]
      ring
    _ = Entry_6_3_1_Fubini.leftCorrectedSeries
          (-1) (-a) (squaredBase q) +
        q * Entry_6_3_1_Fubini.leftCorrectedSeries
          (-q) (-a * q) (squaredBase q) := by
      rw [evenColumns_product_bridge a q hq,
        oddColumns_product_bridge a q hq]

theorem even_entry631_firstTerm (a q : ℂ) (n : ℕ) :
    Entry_6_3_1_Fubini.firstTerm
        (-1) (-a) (squaredBase q) n = thetaTerm a q n := by
  unfold Entry_6_3_1_Fubini.firstTerm thetaTerm squaredBase
  have hpower : (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n * (n + 1)) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
  rw [hpower]
  have hinv : (-1 : ℂ)⁻¹ = -1 := by norm_num
  rw [hinv, neg_pow]
  have hsign : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
    rw [← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega,
      (by simp : Even (2 * (n + 1))).neg_pow]
    simp
  simp only [one_pow, mul_one]
  rw [hsign]
  ring

theorem evenBranch_eq_thetaSeries
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_1_Fubini.leftCorrectedSeries
        (-1) (-a) (squaredBase q) = thetaSeries a q := by
  have hid := Entry_6_3_1_Fubini.correctedIdentity
    (-1) (-a) (squaredBase q) (squaredBase_norm_lt_one q hq)
      (by norm_num)
  unfold Entry_6_3_1_Fubini.correctedStatement at hid
  have hfirst : Entry_6_3_1_Fubini.firstSeries
      (-1) (-a) (squaredBase q) = thetaSeries a q := by
    unfold Entry_6_3_1_Fubini.firstSeries thetaSeries
    exact tsum_congr (even_entry631_firstTerm a q)
  rw [hfirst] at hid
  simpa using hid

theorem entry631_prefactor
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * (1 + (-q)⁻¹) *
        Entry_6_3_1_Coefficients.shiftedTail
          (-q) (squaredBase q) 0 =
      -qOddProduct q := by
  have hQ := squaredBase_norm_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (squaredBase q) hQ 1
  have hfinite : Upstream.finiteQPoch q (squaredBase q) 1 = 1 - q := by
    simp [Upstream.finiteQPoch]
  have hparameter : q * squaredBase q ^ 1 = q ^ 3 := by
    unfold squaredBase
    ring
  rw [hfinite, hparameter] at hsplit
  unfold Entry_6_3_1_Coefficients.shiftedTail qOddProduct squaredBase
  simp only [pow_zero, mul_one]
  have htail : -(-q) * q ^ 2 = q ^ 3 := by ring
  rw [htail]
  field_simp [hq0]
  linear_combination hsplit

theorem q_mul_entry631_firstTerm
    (a q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    q * Entry_6_3_1_Fubini.firstTerm
        (-q) (-a * q) (squaredBase q) n =
      thetaTerm a q n := by
  unfold Entry_6_3_1_Fubini.firstTerm thetaTerm squaredBase
  have hpower : (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n * (n + 1)) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
  have hinv : (-q)⁻¹ ^ (n + 1) = ((-q) ^ (n + 1))⁻¹ := by
    rw [inv_pow]
  rw [hinv, hpower]
  field_simp [hq0, pow_succ, mul_pow]
  ring

theorem entry631_secondTerm (a q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    Entry_6_3_1_Fubini.secondCorrectedTerm
        (-q) (-a * q) (squaredBase q) n =
      auxContinuedTerm a q n := by
  unfold Entry_6_3_1_Fubini.secondCorrectedTerm
    Entry_6_3_1_Coefficients.shiftedTail auxContinuedTerm thetaTerm squaredBase
  have hpower : (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n * (n + 1)) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
  have htail : -(-a * q) * q ^ 2 * (q ^ 2) ^ n =
      a * q * (q ^ 2) ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hinv : (-q)⁻¹ ^ n = ((-q) ^ n)⁻¹ := by
    rw [inv_pow]
  rw [hinv, hpower, htail]
  field_simp [hq0, mul_pow]
  ring

theorem oddBranch_eq_theta_sub_aux
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * Entry_6_3_1_Fubini.leftCorrectedSeries
        (-q) (-a * q) (squaredBase q) =
      thetaSeries a q - qOddProduct q * auxContinuedSeries a q := by
  have hid := Entry_6_3_1_Fubini.correctedIdentity
    (-q) (-a * q) (squaredBase q) (squaredBase_norm_lt_one q hq)
      (neg_ne_zero.mpr hq0)
  unfold Entry_6_3_1_Fubini.correctedStatement at hid
  have hfirst : q * Entry_6_3_1_Fubini.firstSeries
      (-q) (-a * q) (squaredBase q) = thetaSeries a q := by
    unfold Entry_6_3_1_Fubini.firstSeries thetaSeries
    rw [← tsum_mul_left]
    exact tsum_congr (q_mul_entry631_firstTerm a q hq0)
  have hsecond : Entry_6_3_1_Fubini.secondCorrectedSeries
      (-q) (-a * q) (squaredBase q) = auxContinuedSeries a q := by
    unfold Entry_6_3_1_Fubini.secondCorrectedSeries auxContinuedSeries
    exact tsum_congr (entry631_secondTerm a q hq0)
  calc
    q * Entry_6_3_1_Fubini.leftCorrectedSeries
          (-q) (-a * q) (squaredBase q) =
        q * (Entry_6_3_1_Fubini.firstSeries
            (-q) (-a * q) (squaredBase q) +
          (1 + (-q)⁻¹) *
            Entry_6_3_1_Coefficients.shiftedTail
              (-q) (squaredBase q) 0 *
            Entry_6_3_1_Fubini.secondCorrectedSeries
              (-q) (-a * q) (squaredBase q)) := by rw [hid]
    _ = thetaSeries a q - qOddProduct q * auxContinuedSeries a q := by
      rw [mul_add, hfirst, hsecond]
      calc
        thetaSeries a q + q * ((1 + (-q)⁻¹) *
            Entry_6_3_1_Coefficients.shiftedTail
              (-q) (squaredBase q) 0 * auxContinuedSeries a q) =
          thetaSeries a q +
            (q * (1 + (-q)⁻¹) *
              Entry_6_3_1_Coefficients.shiftedTail
                (-q) (squaredBase q) 0) * auxContinuedSeries a q := by ring
        _ = thetaSeries a q - qOddProduct q * auxContinuedSeries a q := by
          rw [entry631_prefactor q hq hq0]
          ring

theorem firstBranch_eq_thetaSeries
    (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (squaredBase q) (squaredBase q) *
        Chapter01.Entry_1_7_1.besselContinuedSeries a (squaredBase q) =
      thetaSeries a q := by
  rw [Chapter01.Entry_1_7_1.equation_1_7_6_continued a (squaredBase q)
    (squaredBase_norm_lt_one q hq)]
  unfold Chapter01.Entry_1_7_1.secondLeftSeries thetaSeries
  exact tsum_congr fun n => (thetaTerm_eq_secondLeftTerm a q n).symm

theorem correctedIdentity_ne_zero
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    correctedStatement a q := by
  rw [correctedStatement,
    leftSeries_eq_correctedBranches a q hq hq0,
    evenBranch_eq_thetaSeries a q hq,
    oddBranch_eq_theta_sub_aux a q hq hq0]
  ring

theorem correctedIdentity_q_zero (a : ℂ) : correctedStatement a 0 := by
  rw [correctedStatement]
  have hleft : leftSeries a 0 = 1 := by
    rw [leftSeries, tsum_eq_single 0]
    · simp [leftTerm]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [leftTerm]
  have htheta : thetaSeries a 0 = 1 := by
    rw [thetaSeries, tsum_eq_single 0]
    · simp [thetaTerm]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [thetaTerm]
  have haux : auxContinuedSeries a 0 = 1 := by
    rw [auxContinuedSeries, tsum_eq_single 0]
    · simp [auxContinuedTerm, thetaTerm,
        Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [auxContinuedTerm, thetaTerm]
  rw [hleft, htheta, haux]
  simp [qOddProduct, squaredBase,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  norm_num

theorem correctedIdentity (a q : ℂ) (hq : ‖q‖ < 1) :
    correctedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact correctedIdentity_q_zero a
  · exact correctedIdentity_ne_zero a q hq hq0

end

end RNotes.PartII.Chapter06.Entry_6_3_5_Auxiliary


