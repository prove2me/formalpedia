-- Prove2me | Definitions.hex_90.hex_1f.Def_RNotes_PartII_Chapter05_Entry_5_3_9
-- name    : RNotes_PartII_Chapter05_Entry_5_3_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:59:16.348601+00:00
-- url     : https://prove2.me/theorems/901f083e-d8a8-574d-a6cc-01d59eb6dff6
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_9
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_9 of the rnote repository at ff7e780a.

import Definitions.hex_b7.hex_58.Def_RNotes_PartII_Chapter05_Entry_5_3_8

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.3.9

The corrected source display specializes Entry 5.3.5 at the primitive sixth
root `-omega^2`.  The unsigned cubic pairing produces the extra finite
`(q;q^2)_n` denominator recorded by the source, while Jacobi's product and
Gauss's formula give the corresponding infinite product.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_9

open RNotes

noncomputable section

/-- The primitive sixth root used in the source specialization.  Writing it
as `-omega^2` keeps all algebra inside the cyclotomic API of Entry 5.3.4. -/
noncomputable def zeta : ℂ :=
  -(Entry_5_3_4.omega ^ 2)

/-- The algebraic parameter used in the proof is exactly the exponential
primitive sixth root printed by the source. -/
theorem zeta_eq_sourceParameter :
    zeta = Complex.exp (Real.pi * Complex.I / 3) := by
  have hsquare :
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 =
        Complex.exp (2 * (2 * Real.pi * Complex.I / 3)) := by
    simpa using
      (Complex.exp_nat_mul (2 * Real.pi * Complex.I / 3) 2).symm
  rw [zeta, Entry_5_3_4.omega]
  calc
    -(Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 2 =
        Complex.exp (Real.pi * Complex.I) *
          Complex.exp (2 * (2 * Real.pi * Complex.I / 3)) := by
      rw [Complex.exp_pi_mul_I, hsquare]
      ring
    _ = Complex.exp
        (Real.pi * Complex.I + 2 * (2 * Real.pi * Complex.I / 3)) := by
      rw [Complex.exp_add]
    _ = Complex.exp
        (Real.pi * Complex.I / 3 + 2 * Real.pi * Complex.I) := by
      congr 1
      ring
    _ = Complex.exp (Real.pi * Complex.I / 3) *
        Complex.exp (2 * Real.pi * Complex.I) := by
      rw [Complex.exp_add]
    _ = Complex.exp (Real.pi * Complex.I / 3) := by
      rw [Complex.exp_two_pi_mul_I, mul_one]

/-- The disk inherited throughout Chapter 5. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The literal unilateral summand in the corrected Entry 5.3.9 display. -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ 3) (q ^ 6) n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch q (q ^ 2) n ^ 2 *
      Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)

/-- The absolutely convergent unilateral series in the source display. -/
noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- Entry 5.3.9 exactly as printed in the pinned corrected edition. -/
def statement (q : ℂ) : Prop :=
  sourceSeries q =
    Chapter01.Entry_1_6_6.psi (q ^ 2) /
        Chapter01.Entry_1_6_6.psi (-q) *
      qPochhammerInfinity (q ^ 6) (q ^ 12)

/-- Ordinary nonvanishing of the finite and analytic denominators occurring
in the source display. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch q (q ^ 2) n ≠ 0) ∧
    (∀ n : ℕ, Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
      Chapter01.Entry_1_6_6.psi (-q) ≠ 0

private theorem norm_pow_lt_one
    (q : ℂ) (hq : sourceDomain q) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-- The sixth-root parameter is nonzero. -/
theorem zeta_ne_zero : zeta ≠ 0 := by
  rw [zeta]
  exact neg_ne_zero.mpr (pow_ne_zero 2 Entry_5_3_4.omega_ne_zero)

/-- The inverse sixth root is `-omega`. -/
theorem zeta_inv : zeta⁻¹ = -Entry_5_3_4.omega := by
  rw [zeta, inv_neg, ← inv_pow, Entry_5_3_4.omega_inv]
  rw [show (Entry_5_3_4.omega ^ 2) ^ 2 = Entry_5_3_4.omega by
    calc
      (Entry_5_3_4.omega ^ 2) ^ 2 = Entry_5_3_4.omega ^ 4 := by ring
      _ = Entry_5_3_4.omega ^ 3 * Entry_5_3_4.omega := by ring
      _ = Entry_5_3_4.omega := by rw [Entry_5_3_4.omega_cube, one_mul]]

/-- The inherited disk excludes every zero of the displayed denominators. -/
theorem sourceDomain_denominatorAdmissible
    (q : ℂ) (hq : sourceDomain q) : DenominatorAdmissible q := by
  exact Entry_5_3_5.sourceDomain_denominatorAdmissible zeta q
    ⟨zeta_ne_zero, hq⟩

/-! ## The printed finite specialization -/

/-- At `a=zeta`, the two numerator factors of Entry 5.3.5 form the
cyclotomic pair `(omega*q;q^2)_n (omega^2*q;q^2)_n`.  Pairing these with one
copy of `(q;q^2)_n` produces `(q^3;q^6)_n`, leaving the second copy of the
finite odd Euler denominator in the corrected display. -/
theorem sourceTerm_eq_specializedTerm
    (q : ℂ) (hq : sourceDomain q) (n : ℕ) :
    sourceTerm q n = Entry_5_3_5.sourceTerm zeta q n := by
  have hadm := Entry_5_3_5.sourceDomain_denominatorAdmissible zeta q
    ⟨zeta_ne_zero, hq⟩
  have hcubic := Entry_5_3_4.finiteCubicPairCleared q n
  unfold sourceTerm Entry_5_3_5.sourceTerm
  rw [zeta_inv, zeta]
  rw [show (-(-Entry_5_3_4.omega ^ 2)) * q =
      Entry_5_3_4.omega ^ 2 * q by ring,
    show (-(-Entry_5_3_4.omega)) * q =
      Entry_5_3_4.omega * q by ring]
  field_simp [hadm.1 n, hadm.2.1 n]
  rw [← hcubic]
  ring

/-- The literal series is the exact `a=zeta` specialization of Entry 5.3.5. -/
theorem sourceSeries_eq_specializedSeries
    (q : ℂ) (hq : sourceDomain q) :
    sourceSeries q = Entry_5_3_5.sourceSeries zeta q := by
  exact tsum_congr (sourceTerm_eq_specializedTerm q hq)

/-- Absolute convergence transported through the exact termwise
specialization. -/
theorem sourceTerm_summable
    (q : ℂ) (hq : sourceDomain q) : Summable (sourceTerm q) := by
  exact (Entry_5_3_5.sourceTerm_summable zeta q ⟨zeta_ne_zero, hq⟩).congr
    (fun n => (sourceTerm_eq_specializedTerm q hq n).symm)

/-! ## Jacobi and Gauss product normalization -/

/-- The cyclotomic factorization needed in the unsigned infinite product. -/
private theorem cubicFactor (x : ℂ) :
    (1 - Entry_5_3_4.omega * x) *
        (1 - Entry_5_3_4.omega ^ 2 * x) * (1 - x) =
      1 - x ^ 3 := by
  linear_combination
    (-x + x ^ 2) * Entry_5_3_4.omega_quadratic +
      (x ^ 2 - x ^ 3) * Entry_5_3_4.omega_cube

/-- The convergent infinite cubic pairing associated with the corrected
sixth-root specialization. -/
theorem infiniteCubicPairCleared
    (q : ℂ) (hq : sourceDomain q) :
    qPochhammerInfinity (Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (Entry_5_3_4.omega ^ 2 * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) =
      qPochhammerInfinity (q ^ 6) (q ^ 12) := by
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hq12 : ‖q ^ 12‖ < 1 := norm_pow_lt_one q hq 12 (by norm_num)
  have hleft :=
    ((qPochhammer_converges (Entry_5_3_4.omega * q ^ 2) (q ^ 4) hq4).mul
      (qPochhammer_converges
        (Entry_5_3_4.omega ^ 2 * q ^ 2) (q ^ 4) hq4)).mul
      (qPochhammer_converges (q ^ 2) (q ^ 4) hq4)
  have hleft' : HasProd (qPochhammerFactor (q ^ 6) (q ^ 12))
      (qPochhammerInfinity (Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
        qPochhammerInfinity (Entry_5_3_4.omega ^ 2 * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 2) (q ^ 4)) := by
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
    change 1 - q ^ 6 * (q ^ 12) ^ n =
      (1 - Entry_5_3_4.omega * q ^ 2 * (q ^ 4) ^ n) *
        (1 - Entry_5_3_4.omega ^ 2 * q ^ 2 * (q ^ 4) ^ n) *
          (1 - q ^ 2 * (q ^ 4) ^ n)
    rw [← hpow]
    simpa [x, mul_assoc] using (cubicFactor x).symm
  exact hleft'.unique (qPochhammer_converges (q ^ 6) (q ^ 12) hq12)

/-- Jacobi's product and the unsigned cubic pairing, before the final Gauss
cancellation. -/
theorem theta_mul_posProduct
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (zeta * q ^ 2) (q ^ 2 / zeta) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) =
      qPochhammerInfinity (q ^ 6) (q ^ 12) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by
  have hfirst : zeta * q ^ 2 =
      -(Entry_5_3_4.omega ^ 2) * q ^ 2 := by rfl
  have hsecond : q ^ 2 / zeta = -Entry_5_3_4.omega * q ^ 2 := by
    rw [div_eq_mul_inv, zeta_inv]
    ring
  rw [hfirst, hsecond]
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have ha : -(Entry_5_3_4.omega ^ 2) * q ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 Entry_5_3_4.omega_ne_zero))
      (pow_ne_zero 2 hq0)
  have hb : -Entry_5_3_4.omega * q ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Entry_5_3_4.omega_ne_zero)
      (pow_ne_zero 2 hq0)
  have hab :
      (-(Entry_5_3_4.omega ^ 2) * q ^ 2) *
          (-Entry_5_3_4.omega * q ^ 2) = q ^ 4 := by
    calc
      _ = Entry_5_3_4.omega ^ 3 * q ^ 4 := by ring
      _ = q ^ 4 := by rw [Entry_5_3_4.omega_cube, one_mul]
  have htheta := ramanujanTheta_eq_thetaProduct
    (-(Entry_5_3_4.omega ^ 2) * q ^ 2)
    (-Entry_5_3_4.omega * q ^ 2) ha hb (by
      rw [hab]
      exact hq4)
  rw [htheta]
  unfold ramanujanThetaProduct
  rw [hab]
  rw [show -(-(Entry_5_3_4.omega ^ 2) * q ^ 2) =
      Entry_5_3_4.omega ^ 2 * q ^ 2 by ring,
    show -(-Entry_5_3_4.omega * q ^ 2) =
      Entry_5_3_4.omega * q ^ 2 by ring]
  calc
    (qPochhammerInfinity (Entry_5_3_4.omega ^ 2 * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4)) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) =
      (qPochhammerInfinity (Entry_5_3_4.omega * q ^ 2) (q ^ 4) *
          qPochhammerInfinity (Entry_5_3_4.omega ^ 2 * q ^ 2) (q ^ 4) *
            qPochhammerInfinity (q ^ 2) (q ^ 4)) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) := by ring
    _ = qPochhammerInfinity (q ^ 6) (q ^ 12) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
      rw [infiniteCubicPairCleared q hq]

/-- Gauss's product at `q^2`, together with the reciprocal product at the
same base. -/
theorem psiPosProductBridge
    (q : ℂ) (hq : sourceDomain q) :
    Chapter01.Entry_1_6_6.psi (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 4) =
      qPochhammerInfinity (q ^ 4) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hpsi := Chapter01.Entry_1_6_6.psi_eq_gaussProduct (q ^ 2) (by
    simpa [Chapter01.Entry_1_6_6.chapterDomain] using hq2)
  have hrecip := Chapter01.Entry_1_5_3.reciprocalProduct (q ^ 2) (by
    simpa [Chapter01.Entry_1_5_3.chapterDomain] using hq2)
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hpsi hrecip
  rw [hpsi, mul_assoc, hrecip, mul_one]

/-- The specialized theta numerator is exactly the product occurring on the
right of Entry 5.3.9. -/
theorem thetaNumeratorBridge
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (zeta * q ^ 2) (q ^ 2 / zeta) =
      Chapter01.Entry_1_6_6.psi (q ^ 2) *
        qPochhammerInfinity (q ^ 6) (q ^ 12) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hpos : qPochhammerInfinity (q ^ 2) (q ^ 4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 4) hq2 hq4
  have hgauss := psiPosProductBridge q hq
  apply mul_left_cancel₀ hpos
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 4) *
          ramanujanTheta (zeta * q ^ 2) (q ^ 2 / zeta) =
        ramanujanTheta (zeta * q ^ 2) (q ^ 2 / zeta) *
          qPochhammerInfinity (q ^ 2) (q ^ 4) := by ring
    _ = qPochhammerInfinity (q ^ 6) (q ^ 12) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) :=
      theta_mul_posProduct q hq hq0
    _ = qPochhammerInfinity (q ^ 2) (q ^ 4) *
          (Chapter01.Entry_1_6_6.psi (q ^ 2) *
            qPochhammerInfinity (q ^ 6) (q ^ 12)) := by
      rw [← hgauss]
      ring

/-! ## Source relation and the literal theorem -/

/-- Away from the proof-local zero degeneracy, the specialized Entry 5.3.5
identity immediately yields the corrected Entry 5.3.9 quotient. -/
theorem identity_of_ne_zero
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) : statement q := by
  have hold := Entry_5_3_5.identity zeta q ⟨zeta_ne_zero, hq⟩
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
  have hold := Entry_5_3_5.identity_zero zeta
  rw [Entry_5_3_5.statement] at hold
  have hspecial : Entry_5_3_5.sourceSeries zeta 0 = 1 := by
    calc
      Entry_5_3_5.sourceSeries zeta 0 = ramanujanTheta 0 0 := by
        simpa [psi_zero] using hold
      _ = 1 := by simpa using ramanujanTheta_right_zero (0 : ℂ)
  rw [sourceSeries_eq_specializedSeries 0 (by norm_num [sourceDomain])]
  exact hspecial

/-- Both sides of the corrected identity equal one at `q=0`. -/
theorem identity_zero : statement 0 := by
  simp [statement, psi_zero,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

/-- The exact source specialization, finite factorization, and Jacobi--Gauss
normalization of the pinned corrected display. -/
theorem relationToSource
    (q : ℂ) (hq : sourceDomain q) (hq0 : q ≠ 0) :
    zeta = Complex.exp (Real.pi * Complex.I / 3) ∧
      (∀ n : ℕ, sourceTerm q n = Entry_5_3_5.sourceTerm zeta q n) ∧
      sourceSeries q = Entry_5_3_5.sourceSeries zeta q ∧
      Entry_5_3_5.statement zeta q ∧
      ramanujanTheta (zeta * q ^ 2) (q ^ 2 / zeta) =
        Chapter01.Entry_1_6_6.psi (q ^ 2) *
          qPochhammerInfinity (q ^ 6) (q ^ 12) ∧
      (Entry_5_3_5.statement zeta q ↔ statement q) := by
  have hs := sourceSeries_eq_specializedSeries q hq
  have ht := thetaNumeratorBridge q hq hq0
  have hnorm :
      (Chapter01.Entry_1_6_6.psi (q ^ 2) *
          qPochhammerInfinity (q ^ 6) (q ^ 12)) /
          Chapter01.Entry_1_6_6.psi (-q) =
        Chapter01.Entry_1_6_6.psi (q ^ 2) /
            Chapter01.Entry_1_6_6.psi (-q) *
          qPochhammerInfinity (q ^ 6) (q ^ 12) := by ring
  have hiff : Entry_5_3_5.statement zeta q ↔ statement q := by
    rw [Entry_5_3_5.statement, statement, ← hs, ht, hnorm]
  exact ⟨zeta_eq_sourceParameter, sourceTerm_eq_specializedTerm q hq, hs,
    Entry_5_3_5.identity zeta q ⟨zeta_ne_zero, hq⟩, ht, hiff⟩

/-- Entry 5.3.9 exactly as printed in the pinned corrected edition,
including the zero endpoint. -/
theorem identity (q : ℂ) (hq : sourceDomain q) : statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero
  · exact identity_of_ne_zero q hq hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_9


