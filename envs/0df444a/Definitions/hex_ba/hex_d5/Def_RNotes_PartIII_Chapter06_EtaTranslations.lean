-- Prove2me | Definitions.hex_ba.hex_d5.Def_RNotes_PartIII_Chapter06_EtaTranslations
-- name    : RNotes_PartIII_Chapter06_EtaTranslations
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:02.451421+00:00
-- url     : https://prove2.me/theorems/bad5f8df-10e6-5b51-bf11-74751959e5a6
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaTranslations
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaTranslations` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaTranslations of the rnote repository at 70aab5fc.

import Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaTranslations
open Complex

noncomputable def tPower (n : ℤ) : ℂ := exp ((Real.pi : ℂ) * I * n / 12)

theorem tPower_add (m n : ℤ) : tPower (m + n) = tPower m * tPower n := by
  unfold tPower
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem tPower_one : tPower 1 = EtaProductPhase.tFactor := by
  simp [tPower, EtaProductPhase.tFactor]

theorem tPower_zero : tPower 0 = 1 := by simp [tPower]

/-- The literal eta product transforms under every integral translation.
Both directions follow from its checked T law, with no analytic producer. -/
theorem etaProduct_T_int (n : ℤ) (z : ℂ) :
    EtaProductPhase.etaProduct (z + n) = tPower n * EtaProductPhase.etaProduct z := by
  induction n using Int.induction_on with
  | zero => simp [tPower_zero]
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, EtaProductPhase.etaProduct_T, ih,
      tPower_add, tPower_one]
    ring
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
    have ht := EtaProductPhase.etaProduct_T (z + ((-(n : ℤ)) : ℂ) - 1)
    rw [sub_add_cancel] at ht
    have hp : tPower (-(n : ℤ)) = EtaProductPhase.tFactor * tPower (-(n : ℤ) - 1) := by
      rw [← tPower_one, ← tPower_add]
      congr 1
      ring
    apply mul_left_cancel₀ (show EtaProductPhase.tFactor ≠ 0 from Complex.exp_ne_zero _)
    simp only [Int.cast_neg, Int.cast_natCast] at ht ih ⊢
    rw [← ht, ih, hp]
    ring

end RNotes.PartIII.Chapter06.EtaTranslations


