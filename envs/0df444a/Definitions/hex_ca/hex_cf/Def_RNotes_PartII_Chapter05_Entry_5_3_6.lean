-- Prove2me | Definitions.hex_ca.hex_cf.Def_RNotes_PartII_Chapter05_Entry_5_3_6
-- name    : RNotes_PartII_Chapter05_Entry_5_3_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:31:54.903924+00:00
-- url     : https://prove2.me/theorems/cacf539b-0bbd-5e8d-8361-683038cad31b
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_6
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_6 of the rnote repository at 10f18208.

import Definitions.hex_39.hex_5b.Def_RNotes_PartII_Chapter05_Entry_5_3_2
import Definitions.hex_ed.hex_0b.Def_RNotes_PartII_Chapter05_Entry_5_3_3
import Definitions.hex_a7.hex_e6.Def_RNotes_PartII_Chapter05_Entry_5_3_5
import Definitions.hex_5e.hex_e5.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Continuity
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.6

The linked signs in the source encode two identities.  The upper-sign
series is Entry 4.2.7 after `q` is replaced by `-q`; the lower-sign series
is Entry 5.3.5 after `(a,q)` is replaced by `(-1,-q)`.  Product identities
then put both specializations over the source denominator `f(-q^4)`.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_6

open RNotes

noncomputable section

/-- The inherited Chapter 5 disk. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The upper-sign summand printed in Entry 5.3.6. -/
noncomputable def plusTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- The lower-sign summand printed in Entry 5.3.6. -/
noncomputable def minusTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

noncomputable def plusSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, plusTerm q n

noncomputable def minusSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, minusTerm q n

/-- The upper-sign identity. -/
def plusStatement (q : ℂ) : Prop :=
  plusSeries q = ramanujanTheta q (q ^ 2) / eulerFunction (q ^ 4)

/-- The lower-sign identity. -/
def minusStatement (q : ℂ) : Prop :=
  minusSeries q = ramanujanTheta (-q) (-q ^ 2) / eulerFunction (q ^ 4)

/-- The simultaneous-sign display, represented as its two correlated
branches. -/
def statement (q : ℂ) : Prop :=
  plusStatement q ∧ minusStatement q

/-- The only displayed denominator is the Euler product `f(-q^4)`. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
    eulerFunction (q ^ 4) ≠ 0

private theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

theorem sourceDomain_denominatorAdmissible
    (q : ℂ) (hq : sourceDomain q) : DenominatorAdmissible q := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  exact ⟨finiteEulerPochhammer_ne_zero (q ^ 4) hq4,
    eulerPochhammerInfinity_ne_zero (q ^ 4) hq4⟩

theorem plusTerm_eq_entry427 (q : ℂ) (n : ℕ) :
    plusTerm q n = Chapter04.Entry_4_2_7.rightTerm (-q) n := by
  have heven : Even (n + n ^ 2) := by
    rw [show n + n ^ 2 = n * (n + 1) by ring]
    exact Nat.even_mul_succ_self n
  have hsign :
      (-1 : ℂ) ^ n * (-q) ^ (n ^ 2) = q ^ (n ^ 2) := by
    rw [show -q = (-1 : ℂ) * q by ring, mul_pow, ← mul_assoc,
      ← pow_add, heven.neg_one_pow, one_mul]
  unfold plusTerm Chapter04.Entry_4_2_7.rightTerm
  rw [show (-q) ^ 2 = q ^ 2 by ring,
    show (-q) ^ 4 = q ^ 4 by ring]
  rw [show (-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n *
      (-q) ^ (n ^ 2) =
        Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) by
      calc
        _ = Upstream.finiteQPoch (-q) (q ^ 2) n *
              ((-1 : ℂ) ^ n * (-q) ^ (n ^ 2)) := by ring
        _ = _ := by rw [hsign]]

theorem plusSeries_eq_entry427 (q : ℂ) :
    plusSeries q = Chapter04.Entry_4_2_7.rightSeries (-q) := by
  exact tsum_congr (plusTerm_eq_entry427 q)

private theorem invPow_mul_triangular (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (q⁻¹) ^ n * (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n ^ 2) := by
  rw [show (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (2 * RNotesQseries.triangular n) by rw [← pow_mul],
    inv_pow]
  field_simp [pow_ne_zero n hq0]
  rw [← pow_add, RNotesQseries.two_mul_triangular]
  congr 1
  ring

/-- The upper-sign series is exactly the left series obtained from the
source's Entry 4.2.3 substitution after changing the base to `q^2`. -/
theorem plusTerm_eq_sourceLeftTerm
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    plusTerm q n =
      Chapter04.Entry_4_2_3.leftTerm 1 q⁻¹ 1 (q ^ 2) n := by
  have hqinv : q⁻¹ ≠ 0 := inv_ne_zero hq0
  have hhom := Chapter04.Entry_4_2_3.literalPoch_mul_pow_eq_homogeneousPoch
    1 q⁻¹ (q ^ 2) hqinv n
  have hparam : -(1 : ℂ) / q⁻¹ = -q := by
    field_simp [hq0]
  rw [hparam] at hhom
  have hden := Chapter02.Entry_2_3_1.finiteQPoch_mul_neg
    (q ^ 2) (q ^ 2) n
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hden
  unfold plusTerm Chapter04.Entry_4_2_3.leftTerm
  simp only [neg_one_mul]
  rw [← hhom, hden]
  congr 1
  rw [mul_assoc, invPow_mul_triangular q hq0 n]

theorem plusSeries_eq_sourceLeftSeries (q : ℂ) (hq0 : q ≠ 0) :
    plusSeries q =
      Chapter04.Entry_4_2_3.leftSeries 1 q⁻¹ 1 (q ^ 2) := by
  exact tsum_congr (plusTerm_eq_sourceLeftTerm q hq0)

theorem minusTerm_eq_entry535
    (q : ℂ) (hq : sourceDomain q) (n : ℕ) :
    minusTerm q n = Entry_5_3_5.sourceTerm (-1) (-q) n := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hneg : Upstream.finiteQPoch (-q) (q ^ 2) n ≠ 0 :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) (q ^ 2) (by first | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hq | (delta sourceDomain; simpa [sourceDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [sourceDomain]) | simp [sourceDomain]) | simpa [sourceDomain] using hq ) hq2 n
  have hparity : (-q) ^ (n ^ 2) = (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
    have heq : (-1 : ℂ) ^ (n ^ 2) = (-1 : ℂ) ^ n := by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · have hn : Even n := ⟨k, by omega⟩
        have hsq : Even (n ^ 2) := ⟨2 * k ^ 2, by rw [hk]; ring⟩
        simp [Even.neg_one_pow hn, Even.neg_one_pow hsq]
      · have hn : Odd n := ⟨k, by omega⟩
        have hsq : Odd (n ^ 2) := ⟨2 * k ^ 2 + 2 * k, by
          rw [hk]
          ring⟩
        simp [Odd.neg_one_pow hn, Odd.neg_one_pow hsq]
    rw [show -q = (-1 : ℂ) * q by ring, mul_pow, heq]
  unfold minusTerm Entry_5_3_5.sourceTerm
  simp only [inv_neg, inv_one, neg_neg, one_mul]
  rw [show (-q) ^ 2 = q ^ 2 by ring,
    show (-q) ^ 4 = q ^ 4 by ring, hparity]
  field_simp [hneg]

theorem minusSeries_eq_entry535 (q : ℂ) (hq : sourceDomain q) :
    minusSeries q = Entry_5_3_5.sourceSeries (-1) (-q) := by
  exact tsum_congr (minusTerm_eq_entry535 q hq)

theorem plusTerm_summable (q : ℂ) (hq : sourceDomain q) :
    Summable (plusTerm q) := by
  exact (Chapter04.Entry_4_2_7.Watson.sourceInfiniteTerm_summable
      (-q) (by first | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hq | (delta sourceDomain; simpa [sourceDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [sourceDomain]) | simp [sourceDomain]) | simpa [sourceDomain] using hq )).congr
    (fun n => by
      rw [Chapter04.Entry_4_2_7.sourceInfiniteTerm_eq_rightTerm]
      exact (plusTerm_eq_entry427 q n).symm)

theorem minusTerm_summable (q : ℂ) (hq : sourceDomain q) :
    Summable (minusTerm q) := by
  have h535 : Entry_5_3_5.sourceDomain (-1) (-q) := by
    exact ⟨by norm_num, by first | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hq | (delta sourceDomain; simpa [sourceDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [sourceDomain]) | simp [sourceDomain]) | simpa [sourceDomain] using hq ⟩
  exact (Entry_5_3_5.sourceTerm_summable (-1) (-q) h535).congr
    (fun n => (minusTerm_eq_entry535 q hq n).symm)

/-- Jacobi's product at `f(-q,-q^2)` is Euler's product `f(-q)`. -/
theorem thetaMinus_eq_euler
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-q) (-q ^ 2) = eulerFunction q := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one q hq 3 (by norm_num)
  have hab : ‖(-q) * (-q ^ 2)‖ < 1 := by
    rw [show (-q) * (-q ^ 2) = q ^ 3 by ring]
    exact hq3
  have htheta := ramanujanTheta_eq_thetaProduct
    (-q) (-q ^ 2) (neg_ne_zero.mpr hq0)
      (neg_ne_zero.mpr (pow_ne_zero 2 hq0)) hab
  have hsplit := Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three
    q q hq
  rw [htheta]
  unfold ramanujanThetaProduct eulerFunction
  rw [show (-q) * (-q ^ 2) = q ^ 3 by ring]
  simpa [show q * q = q ^ 2 by ring,
    show q * q ^ 2 = q ^ 3 by ring] using hsplit.symm

/-- Gauss's product and parity splitting put `psi(-q)` over base `q^4`. -/
theorem psiNeg_mul_negProduct_eq_eulerFour
    (q : ℂ) (hq : sourceDomain q) :
    Chapter01.Entry_1_6_6.psi (-q) * qPochhammerInfinity (-q) q =
      eulerFunction (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hodd : qPochhammerInfinity (q ^ 2) (q ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 4) hq2 hq4
  have heulerPsi := Entry_5_3_2.eulerPsiBridge q hq
  have hpair := qPochhammerInfinity_mul_neg q q hq
  have hsplit := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  have hcancel :
      qPochhammerInfinity (q ^ 2) (q ^ 4) *
          (Chapter01.Entry_1_6_6.psi (-q) *
            qPochhammerInfinity (-q) q) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          eulerFunction (q ^ 4) := by
    calc
      qPochhammerInfinity (q ^ 2) (q ^ 4) *
            (Chapter01.Entry_1_6_6.psi (-q) *
              qPochhammerInfinity (-q) q) =
          (Chapter01.Entry_1_6_6.psi (-q) *
            qPochhammerInfinity (q ^ 2) (q ^ 4)) *
              qPochhammerInfinity (-q) q := by ring
      _ = qPochhammerInfinity q q * qPochhammerInfinity (-q) q := by
        rw [← heulerPsi]
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) := hpair
      _ = qPochhammerInfinity (q ^ 2) (q ^ 4) *
            eulerFunction (q ^ 4) := by
        simpa [eulerFunction, show (q ^ 2) ^ 2 = q ^ 4 by ring,
          show q ^ 2 * q ^ 2 = q ^ 4 by ring] using hsplit
  exact mul_left_cancel₀ hodd hcancel

/-- The upper-sign specialized quotient equals the source quotient. -/
theorem plusProductBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    Chapter03.Entry_3_6_4.phi (-q ^ 3) * eulerFunction (q ^ 4) =
      ramanujanTheta q (q ^ 2) * Chapter01.Entry_1_6_6.psi (-q) := by
  have htheta := Entry_5_3_3.thetaProductBridge q hq hq0
  have hpsi := psiNeg_mul_negProduct_eq_eulerFour q hq
  unfold Chapter03.Entry_3_6_4.phi at htheta
  unfold Chapter03.Entry_3_6_4.phi
  rw [← hpsi]
  calc
    ramanujanTheta (-q ^ 3) (-q ^ 3) *
          (Chapter01.Entry_1_6_6.psi (-q) *
            qPochhammerInfinity (-q) q) =
        Chapter01.Entry_1_6_6.psi (-q) *
          (ramanujanTheta (-q ^ 3) (-q ^ 3) *
            qPochhammerInfinity (-q) q) := by ring
    _ = Chapter01.Entry_1_6_6.psi (-q) *
          ramanujanTheta q (q ^ 2) := by rw [htheta]
    _ = _ := by ring

/-- The lower-sign specialized quotient equals the source quotient. -/
theorem minusProductBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-q ^ 2) (-q ^ 2) * eulerFunction (q ^ 4) =
      ramanujanTheta (-q) (-q ^ 2) * Chapter01.Entry_1_6_6.psi q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hphi := Chapter01.Entry_1_4_9.phiNeg_mul_neg_product (q ^ 2) (by
    simpa [Chapter01.Entry_1_4_9.chapterDomain] using hq2)
  have hpairq := qPochhammerInfinity_mul_neg q q hq
  have hpairq2 := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 2) hq2
  have hpsi := Entry_5_3_3.psiProductBridge q hq
  have htarget := thetaMinus_eq_euler q hq hq0
  have hpairq2' :
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
          qPochhammerInfinity (-(q ^ 2)) (q ^ 2) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using hpairq2
  unfold Chapter01.Entry_1_4_9.phiNeg at hphi
  unfold eulerFunction at htarget ⊢
  rw [htarget, hpsi]
  calc
    ramanujanTheta (-q ^ 2) (-q ^ 2) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) =
        ramanujanTheta (-q ^ 2) (-q ^ 2) *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-(q ^ 2)) (q ^ 2)) := by rw [hpairq2']
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (ramanujanTheta (-q ^ 2) (-q ^ 2) *
            qPochhammerInfinity (-(q ^ 2)) (q ^ 2)) := by ring
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) ^ 2 := by
      rw [hphi]
      ring
    _ = qPochhammerInfinity q q *
          (qPochhammerInfinity (q ^ 2) (q ^ 2) *
            qPochhammerInfinity (-q) q) := by rw [← hpairq]; ring

theorem plusIdentity_of_ne_zero
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) : plusStatement q := by
  have hold := Chapter04.Entry_4_2_7.identity (-q) (by
    first | (have hsimpa_aux := hq; simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hq; simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hq
          | (delta Chapter04.Entry_4_2_7.chapterDomain; simpa [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] using hq)
          | (delta sourceDomain; simpa [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] using hq)
          | (convert hq using 2 <;> first | rfl | (funext n; simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain]) | simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain])
          | simpa [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] using hq )
  have hbridge := plusProductBridge q hq hq0
  have heuler := (sourceDomain_denominatorAdmissible q hq).2
  have hpsi := Chapter04.Entry_4_2_7.psi_ne_zero (-q) (by
    first | (have hsimpa_aux := hq; simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hq; simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hq
          | (delta Chapter04.Entry_4_2_7.chapterDomain; simpa [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] using hq)
          | (delta sourceDomain; simpa [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] using hq)
          | (convert hq using 2 <;> first | rfl | (funext n; simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain]) | simp [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain])
          | simpa [Chapter04.Entry_4_2_7.chapterDomain, sourceDomain] using hq )
  rw [Chapter04.Entry_4_2_7.statement] at hold
  have hold' : plusSeries q =
      Chapter03.Entry_3_6_4.phi (-q ^ 3) /
        Chapter01.Entry_1_6_6.psi (-q) := by
    rw [plusSeries_eq_entry427]
    simpa [show (-q) ^ 3 = -q ^ 3 by ring] using hold.symm
  rw [plusStatement, hold']
  exact (div_eq_div_iff hpsi heuler).2 hbridge

theorem minusIdentity_of_ne_zero
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) : minusStatement q := by
  have h535 : Entry_5_3_5.sourceDomain (-1) (-q) :=
    ⟨by norm_num, by first | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hq | (delta sourceDomain; simpa [sourceDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [sourceDomain]) | simp [sourceDomain]) | simpa [sourceDomain] using hq ⟩
  have hold := Entry_5_3_5.identity (-1) (-q) h535
  have hbridge := minusProductBridge q hq hq0
  have heuler := (sourceDomain_denominatorAdmissible q hq).2
  have hpsi := (Entry_5_3_3.sourceDomain_denominatorAdmissible q hq).2
  rw [Entry_5_3_5.statement] at hold
  have hold' : minusSeries q =
      ramanujanTheta (-q ^ 2) (-q ^ 2) /
        Chapter01.Entry_1_6_6.psi q := by
    rw [minusSeries_eq_entry535 q hq, hold]
    congr 3 <;> ring
  rw [minusStatement, hold']
  exact (div_eq_div_iff hpsi heuler).2 hbridge

@[simp] theorem plusSeries_zero : plusSeries 0 = 1 := by
  rw [plusSeries, tsum_eq_single 0]
  · simp [plusTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [plusTerm, hn]

@[simp] theorem minusSeries_zero : minusSeries 0 = 1 := by
  rw [minusSeries, tsum_eq_single 0]
  · simp [minusTerm, Upstream.finiteQPoch]
  · intro n hn
    simp [minusTerm, hn]

theorem identity_zero : statement 0 := by
  simp [statement, plusStatement, minusStatement,
    ramanujanTheta_right_zero]

/-- The exact source-series specializations and product bridges.  The first
component records the reciprocal/removable Entry 4.2.3 route used for the
upper sign; the second records the Entry 5.3.5 route used for the lower sign. -/
theorem relationToSource
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    plusSeries q =
        Chapter04.Entry_4_2_3.leftSeries 1 q⁻¹ 1 (q ^ 2) ∧
      minusSeries q = Entry_5_3_5.sourceSeries (-1) (-q) ∧
      Chapter03.Entry_3_6_4.phi (-q ^ 3) * eulerFunction (q ^ 4) =
        ramanujanTheta q (q ^ 2) * Chapter01.Entry_1_6_6.psi (-q) ∧
      ramanujanTheta (-q ^ 2) (-q ^ 2) * eulerFunction (q ^ 4) =
        ramanujanTheta (-q) (-q ^ 2) * Chapter01.Entry_1_6_6.psi q := by
  exact ⟨plusSeries_eq_sourceLeftSeries q hq0,
    minusSeries_eq_entry535 q hq, plusProductBridge q hq hq0,
    minusProductBridge q hq hq0⟩

/-- Faithful formalization of both linked-sign identities in Entry 5.3.6. -/
theorem identity (q : ℂ) (hq : sourceDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero
  · exact ⟨plusIdentity_of_ne_zero q hq hq0,
      minusIdentity_of_ne_zero q hq hq0⟩

end

end RNotes.PartII.Chapter05.Entry_5_3_6


