-- Prove2me | Definitions.hex_43.hex_05.Def_RNotes_PartIII_Chapter06_EtaEuclideanStep
-- name    : RNotes_PartIII_Chapter06_EtaEuclideanStep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:04:35.225861+00:00
-- url     : https://prove2.me/theorems/4305fcf0-36b5-5450-bba2-e2b602a20c47
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaEuclideanStep
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaEuclideanStep` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaEuclideanStep of the rnote repository at 70aab5fc.

import Definitions.hex_52.hex_1f.Def_RNotes_PartIII_Chapter06_EtaEuclideanArithmetic
import Definitions.hex_e8.hex_b3.Def_RNotes_PartIII_Chapter06_EtaEuclideanBase

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaEuclideanArithmetic
open Complex
open EtaSCocycle

noncomputable def phaseFactor (a c : ℕ) (d : ℤ) : ℂ :=
  exp ((Real.pi : ℂ) * I * (phase a c d : ℂ))

theorem phaseFactor_zero (d : ℤ) : phaseFactor 0 1 d = EtaTranslations.tPower d := by
  unfold phaseFactor phase EtaTranslations.tPower
  rw [ZuckermanFiniteMultipliers.dedekindPhase_one]
  push_cast
  congr 1
  ring

theorem phaseFactor_reduce {a c : ℕ} {b d : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hdet : (a : ℤ) * d - b * c = 1) :
    phaseFactor (reduceA a c) a b = EtaTranslations.tPower (reduceN a c) *
      exp (-(Real.pi : ℂ) * I / 4) * phaseFactor a c d := by
  unfold phaseFactor EtaTranslations.tPower
  rw [phase_reduce ha hc hdet, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The real scalar matrix identity for a normalized T^n*S step. -/
theorem mobius_TS (a b c d n : ℝ) (ha : 0 < a) (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    mobius (n * a - c) (n * b - d) a b z = -1 / mobius a b c d z + n := by
  have hd0 := linear_ne_zero (d := d) hc hz
  have hn0 := linear_ne_zero (d := b) ha hz
  have hd0' : z * (c : ℂ) + d ≠ 0 := by simpa only [mul_comm] using hd0
  have hn0' : z * (a : ℂ) + b ≠ 0 := by simpa only [mul_comm] using hn0
  unfold mobius
  push_cast
  field_simp [hd0, hn0, hd0', hn0']
  ring

theorem reduced_mobius {a c : ℕ} {b d : ℤ} (ha : 0 < a) (hc : 0 < c)
    {z : ℂ} (hz : 0 < z.im) :
    mobius (reduceA a c) (reduceN a c * b - d) a b z =
      -1 / mobius a b c d z + (reduceN a c : ℤ) := by
  have hrR : (reduceA a c : ℝ) = (reduceN a c : ℝ) * a - c := by
    exact_mod_cast reduce_relation (c := c) ha
  rw [hrR]
  push_cast
  exact mobius_TS a b c d (reduceN a c) (by exact_mod_cast ha) (by exact_mod_cast hc) hz

/-- Recovery from the smaller Euclidean matrix. The two explicit inputs are
the full eta S law and the induction hypothesis for the reduced matrix. -/
theorem etaProduct_step_of_S
    (hS : ∀ w : ℂ, 0 < w.im → EtaProductPhase.etaProduct (-1 / w) =
      EtaSPhase.sFactor w * EtaProductPhase.etaProduct w)
    {a c : ℕ} {b d : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hdet : (a : ℤ) * d - b * c = 1) {z : ℂ} (hz : 0 < z.im)
    (ih : EtaProductPhase.etaProduct (mobius (reduceA a c) (reduceN a c * b - d) a b z) =
      phaseFactor (reduceA a c) a b * EtaSPhase.sFactor ((a : ℂ) * z + b) * EtaProductPhase.etaProduct z) :
    EtaProductPhase.etaProduct (mobius a b c d z) =
      phaseFactor a c d * EtaSPhase.sFactor ((c : ℂ) * z + d) * EtaProductPhase.etaProduct z := by
  have hdetR : (a : ℝ) * d - (b : ℝ) * c = 1 := by exact_mod_cast hdet
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hγ := mobius_im_pos hdetR hcR hz
  have hcoc := sFactor_cocycle_positive hdetR haR hcR hz
  have he : EtaProductPhase.etaProduct (mobius (reduceA a c) (reduceN a c * b - d) a b z) =
      (EtaTranslations.tPower (reduceN a c) * EtaSPhase.sFactor (mobius a b c d z)) *
        EtaProductPhase.etaProduct (mobius a b c d z) := by
    rw [reduced_mobius ha hc hz, EtaTranslations.etaProduct_T_int, hS _ hγ]
    ring
  have ht : EtaTranslations.tPower (reduceN a c) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (mul_ne_zero ht (EtaSPhase.sFactor_ne_zero hγ))
  calc
    _ = EtaProductPhase.etaProduct (mobius (reduceA a c) (reduceN a c * b - d) a b z) := he.symm
    _ = _ := ih
    _ = (EtaTranslations.tPower (reduceN a c) * phaseFactor a c d) *
        (exp (-(Real.pi : ℂ) * I / 4) * EtaSPhase.sFactor ((a : ℂ) * z + b)) *
          EtaProductPhase.etaProduct z := by
      rw [phaseFactor_reduce ha hc hdet]
      ring
    _ = _ := by
      simp only [Complex.ofReal_natCast, Complex.ofReal_intCast] at hcoc
      rw [← hcoc]
      ring

end RNotes.PartIII.Chapter06.EtaEuclideanArithmetic


