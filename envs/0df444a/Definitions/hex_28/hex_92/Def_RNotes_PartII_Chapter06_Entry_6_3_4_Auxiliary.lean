-- Prove2me | Definitions.hex_28.hex_92.Def_RNotes_PartII_Chapter06_Entry_6_3_4_Auxiliary
-- name    : RNotes_PartII_Chapter06_Entry_6_3_4_Auxiliary
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:04:55.944011+00:00
-- url     : https://prove2.me/theorems/28929fc2-fc1e-5921-9e2e-ae1013100bd9
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_4_Auxiliary
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_4_Auxiliary` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 29 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_4_Auxiliary of the rnote repository at ff7e780a.

import Definitions.hex_76.hex_cf.Def_RNotes_PartII_Chapter06_Entry_6_3_1
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Product-tail core for Part II, Entry 6.3.4

The source specializes Theorem 6.2.1 at base `q^2`.  We instead specialize
the already corrected Entry 6.3.1 identity at parameters `(q/a,a*q)` and
reduce its remaining branch to the corrected Part I Entry 9.4.1 identity.
The reduction is one-dimensional: a zero-term split, an index shift, and a
telescoping cubic axis.  No division by an infinite product is used.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_4_Auxiliary

open RNotes Filter Topology
open scoped BigOperators

noncomputable section

noncomputable def squaredBase (q : ℂ) : ℂ := q ^ 2

theorem squaredBase_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) :
    ‖squaredBase q‖ < 1 := by
  rw [squaredBase, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

noncomputable def aProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q) (squaredBase q)

noncomputable def inverseProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-(q / a)) (squaredBase q)

noncomputable def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n + 1) *
    qPochhammerInfinity
      ((-a * q) * squaredBase q ^ (n + 1)) (squaredBase q) *
    qPochhammerInfinity
      (-(q / a) * squaredBase q ^ (n + 1)) (squaredBase q)

noncomputable def continuedLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedLeftTerm a q n

def mainExponent (n : ℕ) : ℕ := 3 * n ^ 2 + 2 * n

noncomputable def mainTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n + 1) * q ^ mainExponent n *
    (1 - a * q ^ (2 * n + 1))

noncomputable def mainSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, mainTerm a q n

noncomputable def oddTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * a ^ (2 * n + 1) * q ^ (n * (n + 1))

noncomputable def oddSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, oddTerm a q n

def correctedStatement (a q : ℂ) : Prop :=
  continuedLeftSeries a q =
    aProduct a q * inverseProduct a q * mainSeries a q - oddSeries a q

/-! ## Entry 6.3.1 specialization -/

theorem continuedLeftTerm_eq_q_mul_entry631
    (a q : ℂ) (n : ℕ) :
    continuedLeftTerm a q n =
      q * Entry_6_3_1_Fubini.leftCorrectedTerm
        (q / a) (a * q) (squaredBase q) n := by
  unfold continuedLeftTerm Entry_6_3_1_Fubini.leftCorrectedTerm
    Entry_6_3_1_Coefficients.shiftedTail squaredBase
  rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [pow_mul]]
  rw [show q ^ (2 * n + 1) = q * q ^ (2 * n) by
    rw [pow_add, pow_one]
    ring]
  ring

theorem continuedLeftSeries_eq_q_mul_entry631 (a q : ℂ) :
    continuedLeftSeries a q =
      q * Entry_6_3_1_Fubini.leftCorrectedSeries
        (q / a) (a * q) (squaredBase q) := by
  rw [continuedLeftSeries, Entry_6_3_1_Fubini.leftCorrectedSeries,
    ← tsum_mul_left]
  exact tsum_congr (continuedLeftTerm_eq_q_mul_entry631 a q)

theorem firstTerm_specialization
    (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    q * Entry_6_3_1_Fubini.firstTerm
        (q / a) (a * q) (squaredBase q) n = -oddTerm a q n := by
  unfold Entry_6_3_1_Fubini.firstTerm oddTerm squaredBase
  have hinv : (q / a)⁻¹ = a / q := by field_simp
  rw [hinv, show (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n * (n + 1)) by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]]
  rw [show (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n by
    rw [pow_succ]
    ring]
  rw [div_pow, mul_pow]
  field_simp [ha, hq0]
  rw [pow_succ']
  rw [show a ^ (2 * n + 1) = a ^ (n + 1) * a ^ n by
    rw [← pow_add]
    congr 1
    omega]
  ring

theorem firstSeries_specialization
    (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) :
    q * Entry_6_3_1_Fubini.firstSeries
        (q / a) (a * q) (squaredBase q) = -oddSeries a q := by
  rw [Entry_6_3_1_Fubini.firstSeries, oddSeries, ← tsum_mul_left,
    ← tsum_neg]
  exact tsum_congr (firstTerm_specialization a q ha hq0)

theorem inverse_prefactor_specialization
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * (1 + (q / a)⁻¹) *
        Entry_6_3_1_Coefficients.shiftedTail
          (q / a) (squaredBase q) 0 =
      a * inverseProduct a q := by
  have hQ := squaredBase_norm_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-(q / a)) (squaredBase q) hQ 1
  simp [Upstream.finiteQPoch, squaredBase] at hsplit
  rw [inverseProduct]
  unfold Entry_6_3_1_Coefficients.shiftedTail squaredBase
  simp only [pow_zero, mul_one]
  change q * (1 + (q / a)⁻¹) *
      qPochhammerInfinity (-(q / a) * q ^ 2) (q ^ 2) =
    a * qPochhammerInfinity (-(q / a)) (q ^ 2)
  rw [hsplit]
  have hinv : (q / a)⁻¹ = a / q := by field_simp
  rw [hinv]
  field_simp [ha, hq0]
  ring

/-! ## Reuse of the global Entry 9.4.1 continuation -/

theorem aux_continued_zero
    (a q : ℂ) :
    Entry_6_3_2_Auxiliary.continuedLeftTerm
        (a / q) (squaredBase q) 0 = aProduct a q := by
  simp only [Entry_6_3_2_Auxiliary.continuedLeftTerm, pow_zero,
    one_mul, Entry_6_3_2_Auxiliary.continuationTail,
    Entry_6_3_1_Coefficients.shiftedTail]
  rw [aProduct]
  dsimp [squaredBase]
  field_simp

theorem aux_continued_succ_eq_neg_a_sq_mul_second
    (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    Entry_6_3_2_Auxiliary.continuedLeftTerm
        (a / q) (squaredBase q) (n + 1) =
      -a ^ 2 * Entry_6_3_1_Fubini.secondCorrectedTerm
        (q / a) (a * q) (squaredBase q) n := by
  unfold Entry_6_3_2_Auxiliary.continuedLeftTerm
    Entry_6_3_2_Auxiliary.continuationTail
    Entry_6_3_1_Fubini.secondCorrectedTerm
    Entry_6_3_1_Coefficients.shiftedTail squaredBase
  have hinv : (q / a)⁻¹ = a / q := by field_simp
  have hpair : (a / q) ^ n * (a * q) ^ n = a ^ (2 * n) := by
    rw [show a ^ (2 * n) = (a ^ 2) ^ n by rw [pow_mul]]
    rw [← mul_pow]
    congr 1
    field_simp [hq0]
  have hleftCoeff :
      (a / q) ^ (2 * (n + 1)) *
          (q ^ 2) ^ RNotesQseries.triangular (n + 1) =
        a ^ (2 * (n + 1)) * q ^ (n * (n + 1)) := by
    have hexp : 2 * RNotesQseries.triangular (n + 1) =
        2 * (n + 1) + n * (n + 1) := by
      have htri := RNotesQseries.two_mul_triangular (n + 1)
      nlinarith
    rw [← pow_mul, hexp, pow_add, div_pow]
    field_simp [hq0]
  have htail :
      -(a / q) * q ^ 2 * (q ^ 2) ^ (n + 1) =
        -(a * q) * q ^ 2 * (q ^ 2) ^ n := by
    field_simp [hq0]
    ring
  have hqtri :
      (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (n * (n + 1)) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
  have hcoeff :
      (-1 : ℂ) ^ (n + 1) * (a / q) ^ (2 * (n + 1)) *
          (q ^ 2) ^ RNotesQseries.triangular (n + 1) =
        -a ^ 2 *
          ((-1 : ℂ) ^ n * (a / q) ^ n * (a * q) ^ n *
            (q ^ 2) ^ RNotesQseries.triangular n) := by
    calc
      _ = (-1 : ℂ) ^ (n + 1) *
          (a ^ (2 * (n + 1)) * q ^ (n * (n + 1))) := by
            rw [mul_assoc, hleftCoeff]
      _ = -a ^ 2 *
          ((-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1))) := by
            rw [show (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n by
              rw [pow_succ]
              ring]
            rw [show a ^ (2 * (n + 1)) = a ^ 2 * a ^ (2 * n) by
              rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add]]
            ring
      _ = _ := by
        rw [← hpair, ← hqtri]
        ring
  rw [hinv, htail]
  change
    ((-1 : ℂ) ^ (n + 1) * (a / q) ^ (2 * (n + 1)) *
      (q ^ 2) ^ RNotesQseries.triangular (n + 1)) *
        qPochhammerInfinity (-(a * q) * q ^ 2 * (q ^ 2) ^ n) (q ^ 2) =
      -a ^ 2 *
        (((-1 : ℂ) ^ n * (a / q) ^ n * (a * q) ^ n *
          (q ^ 2) ^ RNotesQseries.triangular n) *
            qPochhammerInfinity (-(a * q) * q ^ 2 * (q ^ 2) ^ n) (q ^ 2))
  rw [hcoeff]
  ring

theorem aux_continuedSeries_eq_aProduct_sub_a_sq_mul_second
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Entry_6_3_2_Auxiliary.continuedLeftSeries
        (a / q) (squaredBase q) =
      aProduct a q - a ^ 2 *
        Entry_6_3_1_Fubini.secondCorrectedSeries
          (q / a) (a * q) (squaredBase q) := by
  have hQ := squaredBase_norm_lt_one q hq
  have hsum := Entry_6_3_2_Auxiliary.continuedLeftTerm_summable
    (a / q) (squaredBase q) hQ
  rw [Entry_6_3_2_Auxiliary.continuedLeftSeries,
    hsum.tsum_eq_zero_add, aux_continued_zero a q,
    Entry_6_3_1_Fubini.secondCorrectedSeries]
  rw [show (∑' n : ℕ,
      Entry_6_3_2_Auxiliary.continuedLeftTerm
        (a / q) (squaredBase q) (n + 1)) =
      ∑' n : ℕ, (-a ^ 2 *
        Entry_6_3_1_Fubini.secondCorrectedTerm
          (q / a) (a * q) (squaredBase q) n) by
    exact tsum_congr (aux_continued_succ_eq_neg_a_sq_mul_second
      a q ha hq0), tsum_mul_left]
  ring

/-! ## Cubic-axis telescope -/

noncomputable def sourceAxis (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n + 1) * q ^ mainExponent n

theorem sourceAxis_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (sourceAxis a q) := by
  have hbase := Chapter04.Entry_4_2_1.summable_pow_mul_square
    (‖a‖ ^ 3) q (pow_nonneg (norm_nonneg a) 3) hq
  have hmajor : Summable (fun n : ℕ =>
      ‖a‖ * ((‖a‖ ^ 3) ^ n *
        ‖q ^ (n ^ 2)‖)) :=
    hbase.mul_left ‖a‖
  apply hmajor.of_norm_bounded
  intro n
  have hexp : n ^ 2 ≤ mainExponent n := by
    unfold mainExponent
    omega
  have hqpow : ‖q‖ ^ mainExponent n ≤
      ‖q‖ ^ (n ^ 2) := by
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  unfold sourceAxis
  simp only [norm_mul, norm_pow]
  rw [show ‖a‖ ^ (3 * n + 1) = ‖a‖ * (‖a‖ ^ 3) ^ n by
    rw [pow_add, pow_one, pow_mul]
    ring]
  calc
    ‖a‖ * (‖a‖ ^ 3) ^ n * ‖q‖ ^ mainExponent n ≤
        ‖a‖ * (‖a‖ ^ 3) ^ n *
          ‖q‖ ^ (n ^ 2) := by
      exact mul_le_mul_of_nonneg_left hqpow
        (mul_nonneg (norm_nonneg a) (pow_nonneg (pow_nonneg (norm_nonneg a) 3) n))
    _ = ‖a‖ * ((‖a‖ ^ 3) ^ n *
          ‖q‖ ^ (n ^ 2)) := by ring

theorem mainTerm_eq_axis_difference_sub_aux
    (a q : ℂ) (n : ℕ) :
    mainTerm a q n =
      (sourceAxis a q n - sourceAxis a q (n + 1)) -
        a ^ 2 * q *
          Entry_6_3_2_Auxiliary.partialThetaTerm
            (a * q) (squaredBase q) n := by
  unfold mainTerm sourceAxis mainExponent
    Entry_6_3_2_Auxiliary.partialThetaTerm
    Entry_6_3_2_Auxiliary.partialThetaExponent squaredBase
  rw [show (q ^ 2) ^
      (RNotesQseries.triangular n + n ^ 2) =
      q ^ (3 * n ^ 2 + n) by
    rw [← pow_mul]
    congr 1
    have htri := RNotesQseries.two_mul_triangular n
    nlinarith]
  ring

theorem mainSeries_eq_a_sub_a_sq_q_mul_partialTheta
    (a q : ℂ) (hq : ‖q‖ < 1) :
    mainSeries a q =
      a - a ^ 2 * q *
        Entry_6_3_2_Auxiliary.partialThetaSeries
          (a * q) (squaredBase q) := by
  have hp := sourceAxis_summable a q hq
  have hpShift : Summable (fun n : ℕ => sourceAxis a q (n + 1)) := by
    simpa [Function.comp_def] using hp.comp_injective Nat.succ_injective
  have hQ := squaredBase_norm_lt_one q hq
  have haux := Entry_6_3_2_Auxiliary.partialThetaTerm_summable
    (a * q) (squaredBase q) hQ
  have hdiff :
      (∑' n : ℕ, (sourceAxis a q n - sourceAxis a q (n + 1))) =
        sourceAxis a q 0 := by
    calc
      (∑' n : ℕ, (sourceAxis a q n - sourceAxis a q (n + 1))) =
          (∑' n : ℕ, sourceAxis a q n) -
            ∑' n : ℕ, sourceAxis a q (n + 1) := hp.tsum_sub hpShift
      _ = sourceAxis a q 0 := by
        rw [hp.tsum_eq_zero_add]
        ring
  rw [mainSeries]
  calc
    (∑' n : ℕ, mainTerm a q n) =
        ∑' n : ℕ, ((sourceAxis a q n - sourceAxis a q (n + 1)) -
          a ^ 2 * q * Entry_6_3_2_Auxiliary.partialThetaTerm
            (a * q) (squaredBase q) n) :=
      tsum_congr (mainTerm_eq_axis_difference_sub_aux a q)
    _ = (∑' n : ℕ, (sourceAxis a q n - sourceAxis a q (n + 1))) -
        a ^ 2 * q *
          Entry_6_3_2_Auxiliary.partialThetaSeries
            (a * q) (squaredBase q) := by
      rw [(hp.sub hpShift).tsum_sub (haux.mul_left (a ^ 2 * q)),
        tsum_mul_left, Entry_6_3_2_Auxiliary.partialThetaSeries]
    _ = a - a ^ 2 * q *
          Entry_6_3_2_Auxiliary.partialThetaSeries
            (a * q) (squaredBase q) := by
      rw [hdiff]
      simp [sourceAxis, mainExponent]

theorem partialTheta_a_div_q_eq_one_sub_a_mul_main
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Entry_6_3_2_Auxiliary.partialThetaSeries
        (a / q) (squaredBase q) = 1 - a * mainSeries a q := by
  have hQ := squaredBase_norm_lt_one q hq
  have hfun := Entry_6_3_2_Auxiliary.partialThetaSeries_functional
    (a / q) (squaredBase q) hQ
  rw [mainSeries_eq_a_sub_a_sq_q_mul_partialTheta a q hq]
  have hc2 : (a / q) ^ 2 * squaredBase q = a ^ 2 := by
    unfold squaredBase
    field_simp [hq0]
  have hc3 : (a / q) ^ 3 * squaredBase q ^ 2 = a ^ 3 * q := by
    unfold squaredBase
    field_simp [hq0]
  have hcshift : a / q * squaredBase q = a * q := by
    unfold squaredBase
    field_simp [hq0]
  rw [hc2, hc3, hcshift] at hfun
  linear_combination hfun

theorem a_mul_secondSeries_eq_aProduct_mul_mainSeries
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    a * Entry_6_3_1_Fubini.secondCorrectedSeries
        (q / a) (a * q) (squaredBase q) =
      aProduct a q * mainSeries a q := by
  have hQ := squaredBase_norm_lt_one q hq
  have haux := Entry_6_3_2_Auxiliary.correctedIdentity
    (a / q) (squaredBase q) hQ
  rw [Entry_6_3_2_Auxiliary.correctedStatement,
    aux_continuedSeries_eq_aProduct_sub_a_sq_mul_second
      a q ha hq hq0,
    show Entry_6_3_2_Auxiliary.clearingProduct
        (a / q) (squaredBase q) = aProduct a q by
      unfold Entry_6_3_2_Auxiliary.clearingProduct aProduct
      congr 1
      unfold squaredBase
      field_simp [hq0],
    partialTheta_a_div_q_eq_one_sub_a_mul_main a q hq hq0] at haux
  apply mul_left_cancel₀ ha
  linear_combination -haux

/-! ## Corrected theorem -/

theorem correctedIdentity_ne_zero
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    correctedStatement a q := by
  have hQ := squaredBase_norm_lt_one q hq
  have hA : q / a ≠ 0 := div_ne_zero hq0 ha
  have h631 := Entry_6_3_1_Fubini.correctedIdentity
    (q / a) (a * q) (squaredBase q) hQ hA
  rw [Entry_6_3_1_Fubini.correctedStatement] at h631
  rw [correctedStatement, continuedLeftSeries_eq_q_mul_entry631]
  calc
    q * Entry_6_3_1_Fubini.leftCorrectedSeries
          (q / a) (a * q) (squaredBase q) =
        q * (Entry_6_3_1_Fubini.firstSeries
            (q / a) (a * q) (squaredBase q) +
          (1 + (q / a)⁻¹) *
            Entry_6_3_1_Coefficients.shiftedTail
              (q / a) (squaredBase q) 0 *
            Entry_6_3_1_Fubini.secondCorrectedSeries
              (q / a) (a * q) (squaredBase q)) := by rw [h631]
    _ = -oddSeries a q + a * inverseProduct a q *
          Entry_6_3_1_Fubini.secondCorrectedSeries
            (q / a) (a * q) (squaredBase q) := by
      rw [mul_add, firstSeries_specialization a q ha hq0,
        ← inverse_prefactor_specialization a q ha hq hq0]
      ring
    _ = aProduct a q * inverseProduct a q * mainSeries a q -
          oddSeries a q := by
      calc
        -oddSeries a q + a * inverseProduct a q *
              Entry_6_3_1_Fubini.secondCorrectedSeries
                (q / a) (a * q) (squaredBase q) =
            -oddSeries a q + inverseProduct a q *
              (a * Entry_6_3_1_Fubini.secondCorrectedSeries
                (q / a) (a * q) (squaredBase q)) := by ring
        _ = _ := by
          rw [a_mul_secondSeries_eq_aProduct_mul_mainSeries
            a q ha hq hq0]
          ring

theorem correctedIdentity_q_zero (a : ℂ) : correctedStatement a 0 := by
  rw [correctedStatement]
  have hleft : continuedLeftSeries a 0 = 0 := by
    rw [continuedLeftSeries, tsum_eq_single 0]
    · simp [continuedLeftTerm]
    · intro n hn
      simp [continuedLeftTerm]
  have hmain : mainSeries a 0 = a := by
    rw [mainSeries, tsum_eq_single 0]
    · simp [mainTerm, mainExponent]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [mainTerm, mainExponent]
  have hodd : oddSeries a 0 = a := by
    rw [oddSeries, tsum_eq_single 0]
    · simp [oddTerm]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [oddTerm]
  rw [hleft, hmain, hodd]
  simp [aProduct, inverseProduct, squaredBase,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

/-- Pole-safe form of Entry 6.3.4 on the complete printed disk. -/
theorem correctedIdentity (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    correctedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact correctedIdentity_q_zero a
  · exact correctedIdentity_ne_zero a q ha hq hq0

end

end RNotes.PartII.Chapter06.Entry_6_3_4_Auxiliary


