-- Prove2me | Definitions.hex_7e.hex_ce.Def_RNotes_PartII_Chapter05_Entry_5_3_4
-- name    : RNotes_PartII_Chapter05_Entry_5_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:12:36.569986+00:00
-- url     : https://prove2.me/theorems/7ece105a-7346-59e1-b2f7-436e2126e1fc
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_4
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 29 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_4 of the rnote repository at ff7e780a.

import Definitions.hex_40.hex_87.Def_RNotes_PartII_Chapter05_Entry_5_3_1
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.3.4

The corrected source display specializes Entry 5.3.1 at a primitive cube
root parameter.  Cubic pairing gives the printed finite numerator ratio and
the residual `(q^9;q^18)_infinity` product.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_4

open RNotes

noncomputable section

/-- The primitive cube root used in the source specialization. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_isPrimitiveRoot : IsPrimitiveRoot omega 3 := by
  simpa [omega] using
    (Complex.isPrimitiveRoot_exp 3 (by norm_num : (3 : ℕ) ≠ 0))

theorem omega_cube : omega ^ 3 = 1 :=
  omega_isPrimitiveRoot.pow_eq_one

theorem omega_ne_one : omega ≠ 1 :=
  omega_isPrimitiveRoot.ne_one (by norm_num)

theorem omega_ne_zero : omega ≠ 0 := by
  intro hzero
  have h := omega_cube
  rw [hzero] at h
  norm_num at h

theorem omega_quadratic : omega ^ 2 + omega + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr omega_ne_one)
  calc
    (omega - 1) * (omega ^ 2 + omega + 1) = omega ^ 3 - 1 := by ring
    _ = 0 := by rw [omega_cube]; ring
    _ = (omega - 1) * 0 := by ring

theorem omega_inv : omega⁻¹ = omega ^ 2 := by
  field_simp [omega_ne_zero]
  simpa [pow_succ'] using omega_cube.symm

private theorem cubicFactor (x : ℂ) :
    (1 - omega * x) * (1 - omega ^ 2 * x) * (1 - x) = 1 - x ^ 3 := by
  linear_combination
    (-x + x ^ 2) * omega_quadratic + (x ^ 2 - x ^ 3) * omega_cube

/-- Equation (5.3.8), in a denominator-free finite-product form. -/
theorem finiteCubicPairCleared (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (omega * q) (q ^ 2) n *
        Upstream.finiteQPoch (omega ^ 2 * q) (q ^ 2) n *
          Upstream.finiteQPoch q (q ^ 2) n =
      Upstream.finiteQPoch (q ^ 3) (q ^ 6) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ,
        Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      have hbase : (q ^ 6) ^ n = ((q ^ 2) ^ n) ^ 3 := by
        calc
          (q ^ 6) ^ n = q ^ (6 * n) := (pow_mul q 6 n).symm
          _ = q ^ (2 * (n * 3)) := by congr 1; omega
          _ = (q ^ 2) ^ (n * 3) := pow_mul q 2 (n * 3)
          _ = ((q ^ 2) ^ n) ^ 3 := pow_mul (q ^ 2) n 3
      have hparam : q ^ 3 * ((q ^ 2) ^ n) ^ 3 =
          (q * (q ^ 2) ^ n) ^ 3 := by ring
      rw [show
        (Upstream.finiteQPoch (omega * q) (q ^ 2) n *
              (1 - omega * q * (q ^ 2) ^ n)) *
            (Upstream.finiteQPoch (omega ^ 2 * q) (q ^ 2) n *
              (1 - omega ^ 2 * q * (q ^ 2) ^ n)) *
            (Upstream.finiteQPoch q (q ^ 2) n *
              (1 - q * (q ^ 2) ^ n)) =
          (Upstream.finiteQPoch (omega * q) (q ^ 2) n *
            Upstream.finiteQPoch (omega ^ 2 * q) (q ^ 2) n *
              Upstream.finiteQPoch q (q ^ 2) n) *
            ((1 - omega * (q * (q ^ 2) ^ n)) *
              (1 - omega ^ 2 * (q * (q ^ 2) ^ n)) *
                (1 - q * (q ^ 2) ^ n)) by ring,
        ih, cubicFactor, hbase, hparam]

/-- The disk inherited by Entry 5.3.4. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The corrected summand printed in Entry 5.3.4. -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ 3) (q ^ 6) n * q ^ (2 * n ^ 2) /
    (Upstream.finiteQPoch q (q ^ 2) n *
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n))

noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- Entry 5.3.4 exactly as printed in its corrected form. -/
def statement (q : ℂ) : Prop :=
  sourceSeries q =
    ramanujanTheta (-q) (-q ^ 5) / eulerFunction q *
      qPochhammerInfinity (q ^ 9) (q ^ 18)

/-- Ordinary nonvanishing of every denominator displayed by the source. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch q (q ^ 2) n ≠ 0) ∧
    (∀ n : ℕ, Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) ≠ 0) ∧
      eulerFunction q ≠ 0

private theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

theorem sourceDomain_denominatorAdmissible
    (q : ℂ) (hq : sourceDomain q) : DenominatorAdmissible q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  exact ⟨
    fun n => Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hq2 n,
    fun n => finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (2 * n),
    by
      exact eulerPochhammerInfinity_ne_zero q hq⟩

/-- Equation (5.3.8) identifies the corrected source summand with the
`a=-omega` specialization of Entry 5.3.1. -/
theorem sourceTerm_eq_specializedTerm
    (q : ℂ) (hq : sourceDomain q) (n : ℕ) :
    sourceTerm q n = Entry_5_3_1.sourceTerm (-omega) q n := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hp : Upstream.finiteQPoch q (q ^ 2) n ≠ 0 :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hq2 n
  have hd : Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) ≠ 0 :=
    finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (2 * n)
  have hfirst : -(-omega) * q = omega * q := by ring
  have hsecond : -q / (-omega) = omega ^ 2 * q := by
    rw [div_eq_mul_inv, inv_neg, omega_inv]
    ring
  have hpair := finiteCubicPairCleared q n
  rw [sourceTerm, Entry_5_3_1.sourceTerm, hfirst, hsecond]
  field_simp [hp, hd]
  rw [← hpair]
  ring

theorem sourceSeries_eq_specializedSeries
    (q : ℂ) (hq : sourceDomain q) :
    sourceSeries q = Entry_5_3_1.sourceSeries (-omega) q := by
  unfold sourceSeries Entry_5_3_1.sourceSeries
  exact tsum_congr (sourceTerm_eq_specializedTerm q hq)

theorem sourceTerm_summable (q : ℂ) (hq : sourceDomain q) :
    Summable (sourceTerm q) := by
  exact (Entry_5_3_1.sourceTerm_summable (-omega) q hq).congr
    (fun n => (sourceTerm_eq_specializedTerm q hq n).symm)

/-- The infinite cubic pairing underlying equation (5.3.9). -/
theorem infiniteCubicPairCleared (q : ℂ) (hq : sourceDomain q) :
    qPochhammerInfinity (omega * q ^ 3) (q ^ 6) *
        qPochhammerInfinity (omega ^ 2 * q ^ 3) (q ^ 6) *
          qPochhammerInfinity (q ^ 3) (q ^ 6) =
      qPochhammerInfinity (q ^ 9) (q ^ 18) := by
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one q hq 6 (by norm_num)
  have hq18 : ‖q ^ 18‖ < 1 := norm_pow_lt_one q hq 18 (by norm_num)
  have hleft :=
    ((qPochhammer_converges (omega * q ^ 3) (q ^ 6) hq6).mul
      (qPochhammer_converges (omega ^ 2 * q ^ 3) (q ^ 6) hq6)).mul
        (qPochhammer_converges (q ^ 3) (q ^ 6) hq6)
  have hleft' : HasProd (qPochhammerFactor (q ^ 9) (q ^ 18))
      (qPochhammerInfinity (omega * q ^ 3) (q ^ 6) *
        qPochhammerInfinity (omega ^ 2 * q ^ 3) (q ^ 6) *
          qPochhammerInfinity (q ^ 3) (q ^ 6)) := by
    apply hleft.congr_fun
    intro n
    unfold qPochhammerFactor
    let x : ℂ := q ^ 3 * (q ^ 6) ^ n
    have hbase : ((q ^ 6) ^ n) ^ 3 = (q ^ 18) ^ n := by
      calc
        ((q ^ 6) ^ n) ^ 3 = (q ^ 6) ^ (n * 3) :=
          (pow_mul (q ^ 6) n 3).symm
        _ = (q ^ 6) ^ (3 * n) := by rw [Nat.mul_comm]
        _ = ((q ^ 6) ^ 3) ^ n := pow_mul (q ^ 6) 3 n
        _ = (q ^ 18) ^ n := by congr 1; ring
    have hpow : x ^ 3 = q ^ 9 * (q ^ 18) ^ n := by
      dsimp [x]
      rw [mul_pow, hbase]
      ring_nf
    change 1 - q ^ 9 * (q ^ 18) ^ n =
      (1 - omega * q ^ 3 * (q ^ 6) ^ n) *
        (1 - omega ^ 2 * q ^ 3 * (q ^ 6) ^ n) *
          (1 - q ^ 3 * (q ^ 6) ^ n)
    rw [← hpow]
    simpa [x, mul_assoc] using (cubicFactor x).symm
  exact hleft'.unique (qPochhammer_converges (q ^ 9) (q ^ 18) hq18)

/-- The first sentence of the source proof: Entry 5.3.1 at
`a=-omega`. -/
theorem specializedIdentity (q : ℂ) (hq : sourceDomain q) :
    sourceSeries q =
      ramanujanTheta (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) /
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hold := Entry_5_3_1.identity (-omega) q ⟨neg_ne_zero.mpr omega_ne_zero, hq⟩
  have hfirst : -omega * q ^ 3 = (-omega) * q ^ 3 := by ring
  have hsecond : q ^ 3 / (-omega) = -(omega ^ 2) * q ^ 3 := by
    rw [div_eq_mul_inv, inv_neg, omega_inv]
    ring
  rw [Entry_5_3_1.statement] at hold
  rw [sourceSeries_eq_specializedSeries q hq, hold, hfirst, hsecond]

/-- Equation (5.3.9) after Jacobi's triple product and cubic pairing. -/
theorem specializedThetaBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) *
        qPochhammerInfinity (q ^ 3) (q ^ 6) =
      qPochhammerInfinity (q ^ 9) (q ^ 18) *
        qPochhammerInfinity (q ^ 6) (q ^ 6) := by
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one q hq 6 (by norm_num)
  have ha : -omega * q ^ 3 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr omega_ne_zero) (pow_ne_zero 3 hq0)
  have hb : -(omega ^ 2) * q ^ 3 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 omega_ne_zero))
      (pow_ne_zero 3 hq0)
  have hab : (-omega * q ^ 3) * (-(omega ^ 2) * q ^ 3) = q ^ 6 := by
    calc
      (-omega * q ^ 3) * (-(omega ^ 2) * q ^ 3) =
          omega ^ 3 * q ^ 6 := by ring
      _ = q ^ 6 := by rw [omega_cube, one_mul]
  have htheta := ramanujanTheta_eq_thetaProduct
    (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) ha hb (by
      rw [hab]
      exact hq6)
  rw [htheta]
  unfold ramanujanThetaProduct
  rw [hab]
  have hcubic := infiniteCubicPairCleared q hq
  calc
    (qPochhammerInfinity (-(-omega * q ^ 3)) (q ^ 6) *
          qPochhammerInfinity (-(-(omega ^ 2) * q ^ 3)) (q ^ 6) *
            qPochhammerInfinity (q ^ 6) (q ^ 6)) *
        qPochhammerInfinity (q ^ 3) (q ^ 6) =
      (qPochhammerInfinity (omega * q ^ 3) (q ^ 6) *
          qPochhammerInfinity (omega ^ 2 * q ^ 3) (q ^ 6) *
            qPochhammerInfinity (q ^ 3) (q ^ 6)) *
        qPochhammerInfinity (q ^ 6) (q ^ 6) := by ring
    _ = qPochhammerInfinity (q ^ 9) (q ^ 18) *
          qPochhammerInfinity (q ^ 6) (q ^ 6) := by rw [hcubic]

/-- Euler's product split into the residue classes needed by the printed
theta quotient. -/
theorem eulerModSix (q : ℂ) (hq : sourceDomain q) :
    eulerFunction q =
      qPochhammerInfinity q (q ^ 6) *
        qPochhammerInfinity (q ^ 3) (q ^ 6) *
          qPochhammerInfinity (q ^ 5) (q ^ 6) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have heven := qPochhammerInfinity_even_odd q q hq
  have hthree := Chapter03.Entry_3_4_5.qPochhammerInfinity_parameter_mod_three
    q (q ^ 2) hq2
  rw [eulerFunction]
  rw [heven]
  rw [show q * q = q ^ 2 by ring]
  rw [hthree]
  ring_nf

/-- Jacobi's product for the theta function printed on the right. -/
theorem targetThetaProduct
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-q) (-q ^ 5) =
      qPochhammerInfinity q (q ^ 6) *
        qPochhammerInfinity (q ^ 5) (q ^ 6) *
          qPochhammerInfinity (q ^ 6) (q ^ 6) := by
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one q hq 6 (by norm_num)
  have htheta := ramanujanTheta_eq_thetaProduct
    (-q) (-q ^ 5) (neg_ne_zero.mpr hq0)
      (neg_ne_zero.mpr (pow_ne_zero 5 hq0)) (by
        simpa [show (-q) * (-q ^ 5) = q ^ 6 by ring] using hq6)
  simpa [ramanujanThetaProduct,
    show (-q) * (-q ^ 5) = q ^ 6 by ring] using htheta

/-- The product identity which converts the specialized theta quotient to
the corrected right side of Entry 5.3.4. -/
theorem productBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) *
        eulerFunction q =
      ramanujanTheta (-q) (-q ^ 5) *
        qPochhammerInfinity (q ^ 9) (q ^ 18) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  rw [eulerModSix q hq, targetThetaProduct q hq hq0]
  have hspecial := specializedThetaBridge q hq hq0
  calc
    ramanujanTheta (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) *
          (qPochhammerInfinity q (q ^ 6) *
            qPochhammerInfinity (q ^ 3) (q ^ 6) *
              qPochhammerInfinity (q ^ 5) (q ^ 6) *
                qPochhammerInfinity (q ^ 2) (q ^ 2)) =
      (ramanujanTheta (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) *
          qPochhammerInfinity (q ^ 3) (q ^ 6)) *
        qPochhammerInfinity q (q ^ 6) *
          qPochhammerInfinity (q ^ 5) (q ^ 6) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by ring
    _ = (qPochhammerInfinity (q ^ 9) (q ^ 18) *
          qPochhammerInfinity (q ^ 6) (q ^ 6)) *
        qPochhammerInfinity q (q ^ 6) *
          qPochhammerInfinity (q ^ 5) (q ^ 6) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by rw [hspecial]
    _ = (qPochhammerInfinity q (q ^ 6) *
          qPochhammerInfinity (q ^ 5) (q ^ 6) *
            qPochhammerInfinity (q ^ 6) (q ^ 6)) *
        qPochhammerInfinity (q ^ 9) (q ^ 18) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by ring

/-- The finite specialization and two analytic product bridges appearing in
the source proof, collected as an explicit relation-to-source certificate. -/
theorem relationToSource
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    (∀ n : ℕ,
      Upstream.finiteQPoch (omega * q) (q ^ 2) n *
          Upstream.finiteQPoch (omega ^ 2 * q) (q ^ 2) n *
            Upstream.finiteQPoch q (q ^ 2) n =
        Upstream.finiteQPoch (q ^ 3) (q ^ 6) n) ∧
      sourceSeries q = Entry_5_3_1.sourceSeries (-omega) q ∧
      ramanujanTheta (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) *
          qPochhammerInfinity (q ^ 3) (q ^ 6) =
        qPochhammerInfinity (q ^ 9) (q ^ 18) *
          qPochhammerInfinity (q ^ 6) (q ^ 6) ∧
      ramanujanTheta (-omega * q ^ 3) (-(omega ^ 2) * q ^ 3) *
          eulerFunction q =
        ramanujanTheta (-q) (-q ^ 5) *
          qPochhammerInfinity (q ^ 9) (q ^ 18) *
            qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  exact ⟨finiteCubicPairCleared q, sourceSeries_eq_specializedSeries q hq,
    specializedThetaBridge q hq hq0, productBridge q hq hq0⟩

/-- The corrected identity follows from the source specialization away from
the removable endpoint `q=0`. -/
theorem identity_of_ne_zero
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) : statement q := by
  have hold := specializedIdentity q hq
  have hbridge := productBridge q hq hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have heuler : eulerFunction q ≠ 0 := eulerPochhammerInfinity_ne_zero q hq
  have heven : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  rw [statement, hold]
  field_simp [heuler, heven]
  rw [show -(omega * q ^ 3) = -omega * q ^ 3 by ring,
    show -(omega ^ 2 * q ^ 3) = -(omega ^ 2) * q ^ 3 by ring]
  linear_combination hbridge

/-- At `q=0`, both sides of the corrected display equal one. -/
theorem identity_zero : statement 0 := by
  have hfinite : ∀ n : ℕ, RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [RNotesQseries.qPochhammer_succ, ih]
        simp
  have hsource : sourceSeries 0 = 1 := by
    rw [sourceSeries, tsum_eq_single 0]
    · simp [sourceTerm, hfinite]
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [sourceTerm, hfinite]
  have htheta : ramanujanTheta (-(0 : ℂ)) (-(0 : ℂ) ^ 5) = 1 := by
    simpa using ramanujanTheta_right_zero (0 : ℂ)
  rw [statement, hsource, htheta, eulerFunction_zero]
  simp [qPochhammerInfinity, qPochhammerFactor]

/-- Faithful formalization of the corrected Part II, Entry 5.3.4. -/
theorem identity (q : ℂ) (hq : sourceDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero
  · exact identity_of_ne_zero q hq hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_4


