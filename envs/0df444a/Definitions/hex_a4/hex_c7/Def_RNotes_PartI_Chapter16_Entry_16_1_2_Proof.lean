-- Prove2me | Definitions.hex_a4.hex_c7.Def_RNotes_PartI_Chapter16_Entry_16_1_2_Proof
-- name    : RNotes_PartI_Chapter16_Entry_16_1_2_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:56.285174+00:00
-- url     : https://prove2.me/theorems/a4c7f9e1-8f19-59ad-a6ae-17d57dff6489
-- title:
--   Lost Notebook formalization support module PartI.Chapter16.Entry_16_1_2_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter16.Entry_16_1_2_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter16.Entry_16_1_2_Proof of the rnote repository at 70aab5fc.

import Definitions.hex_bb.hex_df.Def_RNotes_PartI_Chapter16_Entry_16_1_2
import Definitions.hex_31.hex_c4.Def_RNotes_PartI_Chapter16_Entry_16_1_1_Proof
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.2 Proof

Derive (16.1.4) from Entry 16.1.1 by translating x by k/2.
After the translation, Entry 16.1.1 is used with m replaced by m+k/2.
The n^2 terms then cancel against q^(n(n+1)/2), where
q = exp(-2k^2), leaving the zero-upper-parameter q-binomial series.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_2_Proof

open RNotes.PartI.Chapter16.Entry_16_1_2
open RNotes
open scoped BigOperators
open MeasureTheory
open RNotes.PartI.Chapter16.Entry_16_1_1
open RNotes.PartI.Chapter16.Entry_16_1_1_Proof
open RNotes.PartII.Chapter01.Entry_1_3_2

/--
The upper-parameter-zero q-binomial theorem in the denominator notation
used by Entry 16.1.1:

  sum_n z^n/(q;q)_n = 1/(z;q)_infinity.
-/
theorem reciprocal_euler
    (q z : ℂ)
    (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) :
    (∑' n : ℕ, z ^ n / finiteQFactorial q n) =
      1 / qPochhammerInfinity z q := by
  have hseries :
      qBinomialSeries 0 q z =
        ∑' n : ℕ, z ^ n / finiteQFactorial q n := by
    rw [qBinomialSeries]
    apply tsum_congr
    intro n
    rw [qBinomialTerm, qBinomialCoefficient,
      finiteQPoch_zero_parameter,
      ← finiteQFactorial_eq_finiteQPoch q n]
    ring

  have hzero :
      qPochhammerInfinity (0 : ℂ) q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]

  calc
    (∑' n : ℕ, z ^ n / finiteQFactorial q n) =
        qBinomialSeries 0 q z :=
      hseries.symm
    _ =
        qPochhammerInfinity (0 * z) q /
          qPochhammerInfinity z q :=
      qBinomialTheorem 0 q z hq hz
    _ =
        1 / qPochhammerInfinity z q := by
      rw [zero_mul, hzero]

/-- Entry 16.1.2 on the direct absolute-convergence domain. -/
theorem entry_16_1_2
    (a : ℂ) (m k : ℝ)
    (hk : k ≠ 0)
    (hgeom : ‖a‖ * Real.exp (2 * m * k) < 1) :
    literalStatement a m k := by
  intro ha
  let q0 : ℂ := Complex.exp (-2 * (k : ℂ) ^ 2)
  let m1 : ℝ := m + k / 2
  let c : ℂ := Complex.exp (-(m * k + k ^ 2 / 4))
  let z : ℂ := a * Complex.exp (2 * m * k)
  have hdom : Entry_16_1_1.printedDomain a k q0 := ⟨ha, rfl⟩
  have hq : ‖q0‖ < 1 := q_in_unit_disk a q0 m1 k hk hdom
  have hrho : rho a m1 k < 1 := by
    rw [rho]
    have hm1 : 2 * m1 * k - k ^ 2 = 2 * m * k := by dsimp [m1]; ring
    rw [hm1]
    exact hgeom
  have h11 := entry_16_1_1 a q0 m1 k hdom hk hrho
  let L : ℝ → ℂ := fun x =>
    Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
      qPochhammerInfinity (-a * Complex.exp (-(k : ℂ) ^ 2 + 2 * k * x)) q0
  let G : ℝ → ℂ := fun x =>
    Complex.exp (-(x : ℂ) ^ 2 + 2 * m1 * x) *
      qPochhammerInfinity (-a * q0 * Complex.exp (2 * k * x)) q0
  have hq_as_exp : q0 = Complex.exp (2 * (-k) * k) := by
    dsimp [q0]
    congr 1
    push_cast
    ring
  have hgauss (x : ℝ) :
      Complex.exp (-↑(x - k / 2) ^ 2 + 2 * ↑m * ↑(x - k / 2)) =
        c * Complex.exp (-↑x ^ 2 + 2 * ↑m1 * ↑x) := by
    dsimp [c, m1]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hparameter (x : ℝ) :
      Complex.exp (-↑k ^ 2 + 2 * ↑k * ↑(x - k / 2)) =
        q0 * Complex.exp (2 * ↑k * ↑x) := by
    rw [hq_as_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have harg (x : ℝ) :
      -a * (q0 * Complex.exp (2 * k * x)) = -a * q0 * Complex.exp (2 * k * x) := by ring
  have htranslate : (∫ x : ℝ, L (x - k / 2) ∂volume) = ∫ x : ℝ, L x ∂volume :=
    integral_sub_right_eq_self (μ := volume) L (k / 2)
  have hshift : (∫ x : ℝ, L x ∂volume) = c * ∫ x : ℝ, G x ∂volume := by
    calc
      (∫ x : ℝ, L x ∂volume) = ∫ x : ℝ, L (x - k / 2) ∂volume := htranslate.symm
      _ = ∫ x : ℝ, c * G x ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp [L, G]
          rw [hgauss x, hparameter x, harg x]
          ring
      _ = c * ∫ x : ℝ, G x ∂volume := by rw [integral_const_mul]
  have hG : (∫ x : ℝ, G x ∂volume) =
      Real.sqrt Real.pi * ∑' n : ℕ,
        Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
          q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n := by
    change (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m1 * x) *
        qPochhammerInfinity (-a * q0 * Complex.exp (2 * k * x)) q0 ∂volume) =
        Real.sqrt Real.pi * ∑' n : ℕ,
          Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
            q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n
    exact h11 hdom
  have hcore (n : ℕ) :
      c * Complex.exp ((m1 + n * k : ℝ) ^ 2) * q0 ^ (n * (n + 1) / 2) =
        Complex.exp (((m ^ 2 : ℝ) : ℂ)) * (Complex.exp (2 * m * k)) ^ n := by
    have htriNat : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      simpa [RNotesQseries.triangular] using RNotesQseries.two_mul_triangular n
    have htriReal : (2 : ℝ) * ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast htriNat
    have hqpow : q0 ^ (n * (n + 1) / 2) =
        Complex.exp (2 * (-k) * ((n * (n + 1) / 2 : ℕ) : ℝ) * k) := by
      rw [hq_as_exp]
      have h_neg_cast : (2 * ↑(-k) * ↑k : ℂ) = (2 * -↑k * ↑k : ℂ) := by
        rw [Complex.ofReal_neg]
        <;> norm_cast
        <;> ring_nf
      have h_exp_pow : (Complex.exp (2 * ↑(-k) * ↑k)) ^ (n * (n + 1) / 2) =
          Complex.exp (2 * ↑(-k) * ↑↑(n * (n + 1) / 2) * ↑k) := by
        rw [exp_pow_nat (-k) k (n * (n + 1) / 2)]
        <;> norm_cast
        <;> ring_nf
      have h_rhs_cast : (2 * ↑(-k) * ↑↑(n * (n + 1) / 2) * ↑k : ℂ) =
          (2 * -↑k * ↑↑(n * (n + 1) / 2) * ↑k : ℂ) := by
        rw [Complex.ofReal_neg]
        <;> norm_cast
        <;> ring_nf
      calc
        (Complex.exp (2 * -↑k * ↑k)) ^ (n * (n + 1) / 2) =
            (Complex.exp (2 * ↑(-k) * ↑k)) ^ (n * (n + 1) / 2) := by
          rw [h_neg_cast]
        _ = Complex.exp (2 * ↑(-k) * ↑↑(n * (n + 1) / 2) * ↑k) := by rw [h_exp_pow]
        _ = Complex.exp (2 * -↑k * ↑↑(n * (n + 1) / 2) * ↑k) := by rw [h_rhs_cast]
    have hreal : -(m * k + k ^ 2 / 4) + (m1 + (n : ℝ) * k) ^ 2 +
        2 * (-k) * ((n * (n + 1) / 2 : ℕ) : ℝ) * k = m ^ 2 + 2 * m * (n : ℝ) * k := by
      rw [show 2 * (-k) * ((n * (n + 1) / 2 : ℕ) : ℝ) * k =
            -k ^ 2 * (2 * ((n * (n + 1) / 2 : ℕ) : ℝ)) by ring]
      rw [htriReal]
      dsimp [m1]
      ring
    have hadd : (((m ^ 2 + 2 * m * (n : ℝ) * k : ℝ) : ℂ)) =
        (((m ^ 2 : ℝ) : ℂ)) + (((2 * m * (n : ℝ) * k : ℝ) : ℂ)) := by norm_cast
    calc
      c * Complex.exp ((m1 + n * k : ℝ) ^ 2) * q0 ^ (n * (n + 1) / 2) =
          Complex.exp (((-(m * k + k ^ 2 / 4) + (m1 + (n : ℝ) * k) ^ 2 +
              2 * (-k) * ((n * (n + 1) / 2 : ℕ) : ℝ) * k : ℝ) : ℂ)) := by
        rw [hqpow]
        dsimp [c]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = Complex.exp (((m ^ 2 + 2 * m * (n : ℝ) * k : ℝ) : ℂ)) := by
        congr 1
        exact congrArg (fun r : ℝ => (r : ℂ)) hreal
      _ = Complex.exp (((m ^ 2 : ℝ) : ℂ)) *
          Complex.exp (((2 * m * (n : ℝ) * k : ℝ) : ℂ)) := by
        rw [hadd, Complex.exp_add]
      _ = Complex.exp (((m ^ 2 : ℝ) : ℂ)) * (Complex.exp (2 * m * k)) ^ n := by
        have h2 : Complex.exp (((2 * m * (n : ℝ) * k : ℝ) : ℂ)) = (Complex.exp (2 * m * k)) ^ n := by
          have h3 : (2 * m * (n : ℝ) * k : ℝ) = (2 * m * k * n : ℝ) := by ring
          rw [h3]
          rw [← Complex.exp_nat_mul]
          <;> norm_cast
          <;> ring_nf
        rw [h2]
  have hzpow (n : ℕ) : z ^ n = a ^ n * (Complex.exp (2 * m * k)) ^ n := by
    dsimp [z]
    rw [mul_pow]
  have hterm (n : ℕ) :
      c * (Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
          q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n) =
        Complex.exp (((m ^ 2 : ℝ) : ℂ)) * (z ^ n / finiteQFactorial q0 n) := by
    calc
      c * (Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
          q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n) =
          (c * Complex.exp ((m1 + n * k : ℝ) ^ 2) * q0 ^ (n * (n + 1) / 2)) *
            a ^ n / finiteQFactorial q0 n := by ring
      _ = (Complex.exp (((m ^ 2 : ℝ) : ℂ)) * (Complex.exp (2 * m * k)) ^ n) *
          a ^ n / finiteQFactorial q0 n := by rw [hcore n]
      _ = Complex.exp (((m ^ 2 : ℝ) : ℂ)) *
          ((a ^ n * (Complex.exp (2 * m * k)) ^ n) / finiteQFactorial q0 n) := by ring
      _ = Complex.exp (((m ^ 2 : ℝ) : ℂ)) * (z ^ n / finiteQFactorial q0 n) := by
        rw [hzpow n]
  have hs : (∑' n : ℕ, c * (Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
        q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n)) =
      ∑' n : ℕ, Complex.exp (((m ^ 2 : ℝ) : ℂ)) * (z ^ n / finiteQFactorial q0 n) := by
    exact tsum_congr hterm
  have hleft : (∑' n : ℕ, c * (Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
        q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n)) =
      c * (∑' n : ℕ, Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
        q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n) := by
    exact tsum_mul_left
  have hright : (∑' n : ℕ, Complex.exp (((m ^ 2 : ℝ) : ℂ)) *
        (z ^ n / finiteQFactorial q0 n)) =
      Complex.exp (((m ^ 2 : ℝ) : ℂ)) *
        (∑' n : ℕ, z ^ n / finiteQFactorial q0 n) := by
    exact tsum_mul_left
  have hseries : c * (∑' n : ℕ, Complex.exp ((m1 + n * k : ℝ) ^ 2) * a ^ n *
        q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n) =
      Complex.exp (((m ^ 2 : ℝ) : ℂ)) * (∑' n : ℕ, z ^ n / finiteQFactorial q0 n) := by
    exact hleft.symm.trans (hs.trans hright)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_exp]
    simpa using hgeom
  have hreciprocal : (∑' n : ℕ, z ^ n / finiteQFactorial q0 n) =
      1 / qPochhammerInfinity z q0 := reciprocal_euler q0 z hq hz
  have hfinal : Real.sqrt Real.pi * Complex.exp (((m ^ 2 : ℝ) : ℂ)) /
        qPochhammerInfinity z q0 =
      Real.sqrt Real.pi * Complex.exp (m ^ 2) /
        qPochhammerInfinity (a * Complex.exp (2 * m * k))
          (Complex.exp (-2 * (k : ℂ) ^ 2)) := by
    dsimp [z, q0]
    <;> norm_cast
    <;> ring_nf
  calc
    (∫ x : ℝ, Complex.exp (-(x : ℂ) ^ 2 + 2 * m * x) *
        qPochhammerInfinity (-a * Complex.exp (-(k : ℂ) ^ 2 + 2 * k * x))
          (Complex.exp (-2 * (k : ℂ) ^ 2))) = ∫ x : ℝ, L x ∂volume := by rfl
    _ = c * ∫ x : ℝ, G x ∂volume := hshift
    _ = c * (Real.sqrt Real.pi * ∑' n : ℕ, Complex.exp ((m1 + n * k : ℝ) ^ 2) *
          a ^ n * q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n) := by rw [hG]
    _ = Real.sqrt Real.pi * (c * ∑' n : ℕ, Complex.exp ((m1 + n * k : ℝ) ^ 2) *
          a ^ n * q0 ^ (n * (n + 1) / 2) / finiteQFactorial q0 n) := by ring
    _ = Real.sqrt Real.pi * (Complex.exp (((m ^ 2 : ℝ) : ℂ)) *
          ∑' n : ℕ, z ^ n / finiteQFactorial q0 n) := by rw [hseries]
    _ = Real.sqrt Real.pi * (Complex.exp (((m ^ 2 : ℝ) : ℂ)) *
          (1 / qPochhammerInfinity z q0)) := by rw [hreciprocal]
    _ = Real.sqrt Real.pi * Complex.exp (((m ^ 2 : ℝ) : ℂ)) /
        qPochhammerInfinity z q0 := by ring
    _ = Real.sqrt Real.pi * Complex.exp (m ^ 2) /
        qPochhammerInfinity (a * Complex.exp (2 * m * k))
          (Complex.exp (-2 * (k : ℂ) ^ 2)) := hfinal

end RNotes.PartI.Chapter16.Entry_16_1_2_Proof


