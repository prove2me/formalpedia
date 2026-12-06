-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_16_1_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:51:55.73871+00:00
-- url     : https://prove2.me/submissions/1ac22cf6-b31a-4cb4-818a-6025a2d58be2

import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_bb.hex_df.Def_RNotes_PartI_Chapter16_Entry_16_1_2
import Definitions.hex_a4.hex_c7.Def_RNotes_PartI_Chapter16_Entry_16_1_2_Proof
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_16_1_2`

Title: A shifted Gaussian product integral as a reciprocal product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.2, p. 367, eq. (16.1.4).
Follows from: `RNotes.PartI.Chapter16.Entry_16_1_2_Proof.entry_16_1_2 (a m k) (hk : k ≠ 0) (hgeom : ‖a‖ * Real.exp (2 * m * k) < 1) : literalStatement a m k`, statement def `RNotes.PartI.Chapter16.Entry_16_1_2.literalStatement` (display (16.1.4), premise `‖a‖ < 1`). The stub imports only the statement module `RNotes.PartI.Chapter16.Entry_16_1_2`; the proof is in `RNotes.PartI.Chapter16.Entry_16_1_2_Proof`, which must be imported.
Difference: the node adds `Integrable f` and `qPochInf (a * exp (2 * m * k)) q ≠ 0`; the rnote statement has neither.
Difference: rnote writes the nome as `Complex.exp (-2 * (k : ℂ) ^ 2)` and other exponentials as `Complex.exp` of complex arguments; the node uses casts of `Real.exp` (equal by `Complex.ofReal_exp` and `push_cast`).
Difference: rnote `qPochhammerInfinity` is the platform `qPochInf` (same product, name only).
-/
open MeasureTheory
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a : ℂ) (m k : ℝ) (hk : k ≠ 0) (ha : ‖a‖ < 1)
    (hgeom : ‖a‖ * Real.exp (2 * m * k) < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) * qPochInf (-a * (Real.exp (-(k ^ 2) + 2 * k * x) : ℂ)) q
    Integrable f ∧ qPochInf (a * (Real.exp (2 * m * k) : ℂ)) q ≠ 0 ∧
      (∫ x : ℝ, f x) =
        (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) / qPochInf (a * (Real.exp (2 * m * k) : ℂ)) q := by
  let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
  let z : ℂ := a * (Real.exp (2 * m * k) : ℂ)
  let f : ℝ → ℂ := fun x =>
    (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) *
      qPochInf (-a * (Real.exp (-(k ^ 2) + 2 * k * x) : ℂ)) q
  change Integrable f ∧ qPochInf z q ≠ 0 ∧
    (∫ x : ℝ, f x) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) / qPochInf z q
  have hP (b r : ℂ) : qPochInf b r = RNotes.qPochhammerInfinity b r := rfl
  have hq : ‖q‖ < 1 := by
    change ‖(Real.exp (-2 * k ^ 2) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_lt_one_iff.mpr
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    linarith
  have hz : ‖z‖ < 1 := by
    change ‖a * (Real.exp (2 * m * k) : ℂ)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hgeom
  have hprod : qPochInf z q ≠ 0 := by
    rw [hP]
    apply RNotes.qPochhammerInfinity_ne_zero z q hq
    intro n
    have hn : ‖q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hzn : ‖z * q ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc
        ‖z‖ * ‖q‖ ^ n ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left hn (norm_nonneg z)
        _ = ‖z‖ := mul_one _
        _ < 1 := hz
    change 1 - z * q ^ n ≠ 0
    intro he
    have he' : (1 : ℂ) = z * q ^ n := sub_eq_zero.mp he
    rw [← he', norm_one] at hzn
    exact (lt_irrefl (1 : ℝ)) hzn
  have hs := RNotes.PartI.Chapter16.Entry_16_1_2_Proof.entry_16_1_2 a m k hk hgeom
  unfold RNotes.PartI.Chapter16.Entry_16_1_2.literalStatement at hs
  have heq : (∫ x : ℝ, f x) =
      (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) / qPochInf z q := by
    simpa only [f, z, q, hP, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using hs ha
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hexp : (Real.exp (m ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hi : (∫ x : ℝ, f x) ≠ 0 := by
    rw [heq]
    exact div_ne_zero (mul_ne_zero hsqrt hexp) hprod
  exact ⟨Integrable.of_integral_ne_zero hi, hprod, heq⟩
