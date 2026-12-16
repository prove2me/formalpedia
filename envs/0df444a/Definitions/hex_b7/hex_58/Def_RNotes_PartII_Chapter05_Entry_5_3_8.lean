-- Prove2me | Definitions.hex_b7.hex_58.Def_RNotes_PartII_Chapter05_Entry_5_3_8
-- name    : RNotes_PartII_Chapter05_Entry_5_3_8
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:42:13.885094+00:00
-- url     : https://prove2.me/theorems/b7584eea-7355-531e-9c73-67eb7a4ae2ff
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_8
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_8` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_8 of the rnote repository at ff7e780a.

import Definitions.hex_7e.hex_ce.Def_RNotes_PartII_Chapter05_Entry_5_3_4
import Definitions.hex_a7.hex_e6.Def_RNotes_PartII_Chapter05_Entry_5_3_5

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.3.8

The source specializes Entry 5.3.5 at its primitive cube root `omega`.
Finite cubic pairing gives the printed summand, while the corresponding
convergent infinite pairing and Gauss's product give the printed quotient.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_8

open RNotes

noncomputable section

/-- The disk inherited throughout Chapter 5. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The literal unilateral summand printed in Entry 5.3.8. -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q ^ 3) (q ^ 6) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n)

/-- The absolutely convergent unilateral series in the source display. -/
noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- Entry 5.3.8 exactly as printed, with the final infinite product outside
the quotient of the two Gauss functions. -/
def statement (q : ℂ) : Prop :=
  sourceSeries q =
    Chapter01.Entry_1_6_6.psi (-q ^ 2) /
        Chapter01.Entry_1_6_6.psi (-q) *
      qPochhammerInfinity (-q ^ 6) (q ^ 12)

/-- Ordinary nonvanishing of the finite and analytic denominators occurring
in the source display. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) ≠ 0) ∧
    Chapter01.Entry_1_6_6.psi (-q) ≠ 0

private theorem norm_pow_lt_one
    (q : ℂ) (hq : sourceDomain q) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-- The inherited disk excludes every zero of the displayed denominators. -/
theorem sourceDomain_denominatorAdmissible
    (q : ℂ) (hq : sourceDomain q) : DenominatorAdmissible q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  refine ⟨fun n => finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (2 * n), ?_⟩
  exact (Entry_5_3_5.sourceDomain_denominatorAdmissible
    Entry_5_3_4.omega q ⟨Entry_5_3_4.omega_ne_zero, hq⟩).2.2

/-! ## The printed finite specialization -/

/-- At `a=omega`, the two numerator factors of Entry 5.3.5 combine with
`(-q;q^2)_n`; the central denominator factorization then gives exactly the
Entry 5.3.8 summand. -/
theorem sourceTerm_eq_specializedTerm
    (q : ℂ) (hq : sourceDomain q) (n : ℕ) :
    sourceTerm q n = Entry_5_3_5.sourceTerm Entry_5_3_4.omega q n := by
  have h535 := Entry_5_3_5.sourceDomain_denominatorAdmissible
    Entry_5_3_4.omega q ⟨Entry_5_3_4.omega_ne_zero, hq⟩
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hneg : Upstream.finiteQPoch (-q) (q ^ 2) n ≠ 0 :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) (q ^ 2) (by simpa [sourceDomain] using hq) hq2 n
  have hcubic :
      Upstream.finiteQPoch (-(q * Entry_5_3_4.omega)) (q ^ 2) n *
          Upstream.finiteQPoch (-(q * Entry_5_3_4.omega ^ 2)) (q ^ 2) n *
            Upstream.finiteQPoch (-q) (q ^ 2) n =
        Upstream.finiteQPoch (-(q ^ 3)) (q ^ 6) n := by
    convert Entry_5_3_4.finiteCubicPairCleared (-q) n using 1 <;> (try rfl) <;> ring
  unfold sourceTerm Entry_5_3_5.sourceTerm
  rw [Entry_5_3_4.omega_inv,
    show (-Entry_5_3_4.omega) * q =
      -(q * Entry_5_3_4.omega) by ring,
    show (-(Entry_5_3_4.omega ^ 2)) * q =
      -(q * Entry_5_3_4.omega ^ 2) by ring,
    Entry_5_3_5.centralDenominatorFactorization q n]
  field_simp [h535.1 n, hneg, h535.2.1 n]
  rw [← hcubic]
  ring

/-- The literal series is the exact `a=omega` specialization of Entry 5.3.5. -/
theorem sourceSeries_eq_specializedSeries
    (q : ℂ) (hq : sourceDomain q) :
    sourceSeries q = Entry_5_3_5.sourceSeries Entry_5_3_4.omega q := by
  exact tsum_congr (sourceTerm_eq_specializedTerm q hq)

/-- Absolute convergence transported through the exact termwise
specialization. -/
theorem sourceTerm_summable
    (q : ℂ) (hq : sourceDomain q) : Summable (sourceTerm q) := by
  exact (Entry_5_3_5.sourceTerm_summable Entry_5_3_4.omega q
    ⟨Entry_5_3_4.omega_ne_zero, hq⟩).congr
      (fun n => (sourceTerm_eq_specializedTerm q hq n).symm)

/-! ## Jacobi and Gauss product normalization -/

/-- The cyclotomic factorization needed after inserting the negative
square parameter in the Jacobi product. -/
private theorem negativeCubicFactor (x : ℂ) :
    (1 + Entry_5_3_4.omega * x) *
        (1 + Entry_5_3_4.omega ^ 2 * x) * (1 + x) =
      1 + x ^ 3 := by
  calc
    _ = 1 + (Entry_5_3_4.omega ^ 2 + Entry_5_3_4.omega + 1) * x +
          (Entry_5_3_4.omega ^ 3 + Entry_5_3_4.omega ^ 2 +
            Entry_5_3_4.omega) * x ^ 2 +
          Entry_5_3_4.omega ^ 3 * x ^ 3 := by ring
    _ = 1 + x ^ 3 := by
      rw [Entry_5_3_4.omega_cube]
      linear_combination
        (x + x ^ 2) * Entry_5_3_4.omega_quadratic

/-- The convergent infinite cubic pairing in the source's Jacobi-product
calculation. -/
theorem infiniteCubicPairCleared
    (q : ℂ) (hq : sourceDomain q) :
    qPochhammerInfinity (-Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (-(Entry_5_3_4.omega ^ 2) * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 2) (q ^ 4) =
      qPochhammerInfinity (-q ^ 6) (q ^ 12) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hq12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one q hq 12 (by norm_num)
  have hleft :=
    ((qPochhammer_converges (-Entry_5_3_4.omega * q ^ 2) (q ^ 4) hq4).mul
      (qPochhammer_converges
        (-(Entry_5_3_4.omega ^ 2) * q ^ 2) (q ^ 4) hq4)).mul
      (qPochhammer_converges (-q ^ 2) (q ^ 4) hq4)
  have hleft' : HasProd (qPochhammerFactor (-q ^ 6) (q ^ 12))
      (qPochhammerInfinity (-Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (-(Entry_5_3_4.omega ^ 2) * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-q ^ 2) (q ^ 4)) := by
    apply hleft.congr_fun
    intro n
    unfold qPochhammerFactor
    let x : ℂ := q ^ 2 * (q ^ 4) ^ n
    have hbase : ((q ^ 4) ^ n) ^ 3 = (q ^ 12) ^ n := by
      calc
        ((q ^ 4) ^ n) ^ 3 = (q ^ 4) ^ (n * 3) :=
          (pow_mul (q ^ 4) n 3).symm
        _ = (q ^ 4) ^ (3 * n) := by rw [Nat.mul_comm]
        _ = ((q ^ 4) ^ 3) ^ n := pow_mul (q ^ 4) 3 n
        _ = (q ^ 12) ^ n := by congr 1; ring
    have hpow : x ^ 3 = q ^ 6 * (q ^ 12) ^ n := by
      dsimp [x]
      rw [mul_pow, hbase]
      ring_nf
    change 1 - (-q ^ 6) * (q ^ 12) ^ n =
      (1 - (-Entry_5_3_4.omega * q ^ 2) * (q ^ 4) ^ n) *
        (1 - (-(Entry_5_3_4.omega ^ 2) * q ^ 2) * (q ^ 4) ^ n) *
          (1 - (-q ^ 2) * (q ^ 4) ^ n)
    rw [show 1 - (-q ^ 6) * (q ^ 12) ^ n =
        1 + q ^ 6 * (q ^ 12) ^ n by ring,
      ← hpow]
    simpa [x, mul_assoc] using (negativeCubicFactor x).symm
  exact hleft'.unique
    (qPochhammer_converges (-q ^ 6) (q ^ 12) hq12)

/-- Jacobi's product and the infinite cubic pairing, before the final Gauss
cancellation. -/
theorem theta_mul_negProduct
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (Entry_5_3_4.omega * q ^ 2)
          (q ^ 2 / Entry_5_3_4.omega) *
        qPochhammerInfinity (-q ^ 2) (q ^ 4) =
      qPochhammerInfinity (-q ^ 6) (q ^ 12) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
  have hparam : q ^ 2 / Entry_5_3_4.omega =
      Entry_5_3_4.omega ^ 2 * q ^ 2 := by
    rw [div_eq_mul_inv, Entry_5_3_4.omega_inv]
    ring
  rw [hparam]
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have ha : Entry_5_3_4.omega * q ^ 2 ≠ 0 :=
    mul_ne_zero Entry_5_3_4.omega_ne_zero (pow_ne_zero 2 hq0)
  have hb : Entry_5_3_4.omega ^ 2 * q ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 Entry_5_3_4.omega_ne_zero)
      (pow_ne_zero 2 hq0)
  have hab :
      (Entry_5_3_4.omega * q ^ 2) *
          (Entry_5_3_4.omega ^ 2 * q ^ 2) = q ^ 4 := by
    calc
      _ = Entry_5_3_4.omega ^ 3 * q ^ 4 := by ring
      _ = q ^ 4 := by rw [Entry_5_3_4.omega_cube, one_mul]
  have htheta := ramanujanTheta_eq_thetaProduct
    (Entry_5_3_4.omega * q ^ 2)
    (Entry_5_3_4.omega ^ 2 * q ^ 2) ha hb (by
      rw [hab]
      exact hq4)
  rw [htheta]
  unfold ramanujanThetaProduct
  rw [hab]
  rw [show -(Entry_5_3_4.omega * q ^ 2) =
      -Entry_5_3_4.omega * q ^ 2 by ring,
    show -(Entry_5_3_4.omega ^ 2 * q ^ 2) =
      -(Entry_5_3_4.omega ^ 2) * q ^ 2 by ring]
  calc
    (qPochhammerInfinity (-Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-(Entry_5_3_4.omega ^ 2) * q ^ 2) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4)) *
        qPochhammerInfinity (-q ^ 2) (q ^ 4) =
      (qPochhammerInfinity (-Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (-(Entry_5_3_4.omega ^ 2) * q ^ 2) (q ^ 4) *
            qPochhammerInfinity (-q ^ 2) (q ^ 4)) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by ring
    _ = qPochhammerInfinity (-q ^ 6) (q ^ 12) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
      rw [infiniteCubicPairCleared q hq]

/-- The specialized theta numerator is exactly the product occurring on the
right of Entry 5.3.8. -/
theorem thetaNumeratorBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (Entry_5_3_4.omega * q ^ 2)
        (q ^ 2 / Entry_5_3_4.omega) =
      Chapter01.Entry_1_6_6.psi (-q ^ 2) *
        qPochhammerInfinity (-q ^ 6) (q ^ 12) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hneg : qPochhammerInfinity (-q ^ 2) (q ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q ^ 2) (q ^ 4)
      (by simpa [sourceDomain] using hq2) hq4
  have hgauss := Entry_5_3_5.psiNegProductBridge (q ^ 2) hq2
  have hgauss' :
      Chapter01.Entry_1_6_6.psi (-q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 4) =
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using hgauss
  apply mul_left_cancel₀ hneg
  calc
    qPochhammerInfinity (-q ^ 2) (q ^ 4) *
          ramanujanTheta (Entry_5_3_4.omega * q ^ 2)
            (q ^ 2 / Entry_5_3_4.omega) =
        ramanujanTheta (Entry_5_3_4.omega * q ^ 2)
            (q ^ 2 / Entry_5_3_4.omega) *
          qPochhammerInfinity (-q ^ 2) (q ^ 4) := by ring
    _ = qPochhammerInfinity (-q ^ 6) (q ^ 12) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) :=
      theta_mul_negProduct q hq hq0
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 4) *
          (Chapter01.Entry_1_6_6.psi (-q ^ 2) *
            qPochhammerInfinity (-q ^ 6) (q ^ 12)) := by
      rw [← hgauss']
      ring

/-! ## Source relation and the literal theorem -/

/-- Away from the proof-local zero degeneracy, the specialized Entry 5.3.5
identity immediately yields the printed Entry 5.3.8 quotient. -/
theorem identity_of_ne_zero
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) : statement q := by
  have hold := Entry_5_3_5.identity Entry_5_3_4.omega q
    ⟨Entry_5_3_4.omega_ne_zero, hq⟩
  rw [Entry_5_3_5.statement] at hold
  rw [statement, sourceSeries_eq_specializedSeries q hq, hold,
    thetaNumeratorBridge q hq hq0]
  ring

private theorem psi_zero : Chapter01.Entry_1_6_6.psi 0 = 1 := by
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct 0 (by
    norm_num [Chapter01.Entry_1_6_6.chapterDomain])
  simpa [Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base] using hpsi

/-- The source series has its literal value one at the included zero nome. -/
@[simp] theorem sourceSeries_zero : sourceSeries 0 = 1 := by
  have hold := Entry_5_3_5.identity_zero Entry_5_3_4.omega
  rw [Entry_5_3_5.statement] at hold
  have hspecial : Entry_5_3_5.sourceSeries Entry_5_3_4.omega 0 = 1 := by
    calc
      Entry_5_3_5.sourceSeries Entry_5_3_4.omega 0 =
          ramanujanTheta 0 0 := by simpa [psi_zero] using hold
      _ = 1 := by simpa using ramanujanTheta_right_zero (0 : ℂ)
  rw [sourceSeries_eq_specializedSeries 0 (by norm_num [sourceDomain])]
  exact hspecial

/-- Both sides of the printed identity equal one at `q=0`. -/
theorem identity_zero : statement 0 := by
  simp [statement, psi_zero,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

/-- The exact source specialization, its finite term identification, and the
Jacobi--Gauss numerator normalization. -/
theorem relationToSource
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    (∀ n : ℕ,
      sourceTerm q n = Entry_5_3_5.sourceTerm Entry_5_3_4.omega q n) ∧
      sourceSeries q = Entry_5_3_5.sourceSeries Entry_5_3_4.omega q ∧
      Entry_5_3_5.statement Entry_5_3_4.omega q ∧
      ramanujanTheta (Entry_5_3_4.omega * q ^ 2)
          (q ^ 2 / Entry_5_3_4.omega) =
        Chapter01.Entry_1_6_6.psi (-q ^ 2) *
          qPochhammerInfinity (-q ^ 6) (q ^ 12) ∧
      (Entry_5_3_5.statement Entry_5_3_4.omega q ↔ statement q) := by
  have hs := sourceSeries_eq_specializedSeries q hq
  have ht := thetaNumeratorBridge q hq hq0
  have hnorm :
      (Chapter01.Entry_1_6_6.psi (-q ^ 2) *
          qPochhammerInfinity (-q ^ 6) (q ^ 12)) /
          Chapter01.Entry_1_6_6.psi (-q) =
        Chapter01.Entry_1_6_6.psi (-q ^ 2) /
            Chapter01.Entry_1_6_6.psi (-q) *
          qPochhammerInfinity (-q ^ 6) (q ^ 12) := by ring
  have hiff : Entry_5_3_5.statement Entry_5_3_4.omega q ↔ statement q := by
    rw [Entry_5_3_5.statement, statement, ← hs, ht, hnorm]
  exact ⟨sourceTerm_eq_specializedTerm q hq, hs,
    Entry_5_3_5.identity Entry_5_3_4.omega q
      ⟨Entry_5_3_4.omega_ne_zero, hq⟩,
    ht, hiff⟩

/-- Entry 5.3.8 exactly as printed, including the zero endpoint. -/
theorem identity (q : ℂ) (hq : sourceDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero
  · exact identity_of_ne_zero q hq hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_8


