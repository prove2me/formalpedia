-- Prove2me | Definitions.hex_11.hex_6c.Def_VSubmissionRecordProgressionCarry
-- name    : VSubmissionRecordProgressionCarry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:43:31.086218+00:00
-- url     : https://prove2.me/theorems/116c87c3-ac44-5013-bcb7-b0dd672334b0
-- title:
--   Van der Waerden module Submission.Record.ProgressionCarry
-- statement:
--   Module `Submission.Record.ProgressionCarry` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_18.hex_1f.Def_VSubmissionOAICombinatoricsProgressionColoringCyclicModel
import Mathlib.Tactic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

/-- The integer carry at a class start lies in the source's finite range.
This isolates the bounded part of the augmented-word code: the class index
`j` is below `h`, the residue `t` is in `[0,h)`, and the residual return
vector `beta` is smaller than `1/h`. -/
theorem progression_carry_mem_Icc {h j : ℕ} (hh : 0 < h) (hj : j < h)
    (t : ℤ) (ht0 : 0 ≤ t) (hth : t < h) (beta A Y : ℝ) (m : ℤ)
    (hbeta : |beta| < 1 / (h : ℝ))
    (hA : -(1 / 2 : ℝ) ≤ A ∧ A < 1 / 2)
    (hY : -(1 / 2 : ℝ) ≤ Y ∧ Y < 1 / 2)
    (hcarry : Y = A + ((j : ℝ) / h) * ((t : ℝ) + beta) - m) :
    -(1 : ℤ) ≤ m ∧ m ≤ (h : ℤ) - 1 := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hjR : 0 ≤ (j : ℝ) / h := by positivity
  have hjlt : (j : ℝ) / h < 1 := (div_lt_one hhR).2 (by exact_mod_cast hj)
  have ht0R : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have hthR : (t : ℝ) < h := by exact_mod_cast hth
  have hbetaLo : -(1 / (h : ℝ)) < beta := (abs_lt.mp hbeta).1
  have hbetaHi : beta < 1 / (h : ℝ) := (abs_lt.mp hbeta).2
  have hmEq : (m : ℝ) = A + ((j : ℝ) / h) * ((t : ℝ) + beta) - Y := by
    linarith [hcarry]
  have hprodLower : ((j : ℝ) / h) * beta > -(1 / (h : ℝ)) := by
    by_cases hbpos : 0 ≤ beta
    · have : 0 ≤ ((j : ℝ) / h) * beta := mul_nonneg hjR hbpos
      linarith
    · have hbneg : beta < 0 := lt_of_not_ge hbpos
      have hqbeta : beta ≤ ((j : ℝ) / h) * beta := by
        simpa using (mul_le_mul_of_nonpos_right hjlt.le hbneg.le)
      linarith [hbetaLo]
  have hInv : 1 / (h : ℝ) ≤ 1 := by
    apply (div_le_one hhR).2
    have hhOne : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    exact hhOne
  have hmLower : (-(2 : ℝ)) < (m : ℝ) := by
    rw [hmEq]
    nlinarith [mul_nonneg hjR ht0R, hA.1, hY.2, hprodLower, hInv]
  have hmUpper : (m : ℝ) < h := by
    rw [hmEq]
    by_cases hhone : h = 1
    · subst h
      have hjzero : j = 0 := by omega
      subst j
      norm_num at hjR hjlt
      nlinarith [hmEq, hA.2, hY.1]
    · have hh2 : 2 ≤ h := by omega
      have hh2R : (2 : ℝ) ≤ h := by exact_mod_cast hh2
      have hqT : ((j : ℝ) / h) * (t : ℝ) ≤ ((h - 1 : ℕ) : ℝ)^2 / h := by
        have hjBound : (j : ℝ) / h ≤ ((h - 1 : ℕ) : ℝ) / h := by
          apply div_le_div_of_nonneg_right ?_ (le_of_lt hhR)
          exact_mod_cast (show j ≤ h - 1 by omega)
        have htBound : (t : ℝ) ≤ (h - 1 : ℝ) := by
          exact_mod_cast (show t ≤ (h : ℤ) - 1 by omega)
        have htBound0 : 0 ≤ (h - 1 : ℝ) := by linarith
        calc
          _ ≤ (((h - 1 : ℕ) : ℝ) / h) * (h - 1 : ℝ) :=
            mul_le_mul hjBound htBound (by positivity) (by positivity)
          _ = ((h - 1 : ℕ) : ℝ)^2 / h := by
            have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ h)]
              norm_num
            rw [hcast]
            ring
      have hqBeta : ((j : ℝ) / h) * beta < 1 / h := by
        have hqle : (j : ℝ) / h ≤ 1 := hjlt.le
        have hqnonneg : 0 ≤ (j : ℝ) / h := hjR
        by_cases hbpos : 0 ≤ beta
        · calc
            _ ≤ beta := by nlinarith
            _ < 1 / h := hbetaHi
        · have hbneg : beta < 0 := lt_of_not_ge hbpos
          have hmul : ((j : ℝ) / h) * beta ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hqnonneg hbneg.le
          linarith
      have hpoly : ((h - 1 : ℕ) : ℝ)^2 / h + 1 + 1 / h ≤ h := by
        have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ h)]
          norm_num
        rw [hcast]
        have hpoly' : ((h : ℝ) - 1) ^ 2 + h + 1 ≤ (h : ℝ) ^ 2 := by
          nlinarith [hh2R]
        calc
          _ = (((h : ℝ) - 1) ^ 2 + h + 1) / h := by field_simp
          _ ≤ h := (div_le_iff₀ hhR).2 (by nlinarith [hpoly'])
      nlinarith [hA.2, hY.1, hqT, hqBeta, hpoly]
  constructor
  · exact_mod_cast (show (-2 : ℝ) < (m : ℝ) by exact hmLower)
  · have hmInt : m < (h : ℤ) := by exact_mod_cast hmUpper
    omega

/-- Reducing the integer coefficient of a rational path modulo its return
period produces the finite residue plus an integer carry. -/
theorem progression_carry_of_rational_path {h j : ℕ} (hh : 0 < h) (hj : j < h)
    (L : ℤ) (beta A Y : ℝ)
    (hpath : ∃ z : ℤ, Y - A - ((j : ℝ) / h) * ((L : ℝ) + beta) = z)
    (hbeta : |beta| < 1 / (h : ℝ))
    (hA : -(1 / 2 : ℝ) ≤ A ∧ A < 1 / 2)
    (hY : -(1 / 2 : ℝ) ≤ Y ∧ Y < 1 / 2) :
    ∃ t m : ℤ, 0 ≤ t ∧ t < h ∧ t = L % (h : ℤ) ∧
      -(1 : ℤ) ≤ m ∧ m ≤ (h : ℤ) - 1 ∧
      Y = A + ((j : ℝ) / h) * ((t : ℝ) + beta) - m := by
  let t : ℤ := L % (h : ℤ)
  let q : ℤ := L / (h : ℤ)
  have hhZ : 0 < (h : ℤ) := by exact_mod_cast hh
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact Int.emod_nonneg _ (by omega)
  have hth : t < h := by
    dsimp [t]
    exact Int.emod_lt_of_pos _ hhZ
  have hLZ : L = t + (h : ℤ) * q := by
    dsimp [t, q]
    linarith [Int.emod_add_mul_ediv L (h : ℤ)]
  have hLR : (L : ℝ) = (t : ℝ) + (h : ℝ) * (q : ℝ) := by exact_mod_cast hLZ
  obtain ⟨z, hz⟩ := hpath
  have hquot : ((j : ℝ) / h) * ((h : ℝ) * (q : ℝ)) = (j : ℝ) * q := by
    have hhR : (h : ℝ) ≠ 0 := by positivity
    field_simp
  have hsplit : ((j : ℝ) / h) *
      ((t : ℝ) + (h : ℝ) * (q : ℝ) + beta) =
      ((j : ℝ) / h) * ((t : ℝ) + beta) + (j : ℝ) * q := by
    calc
      _ = ((j : ℝ) / h) * ((t : ℝ) + beta + (h : ℝ) * q) := by
        congr 1
        ring
      _ = ((j : ℝ) / h) * ((t : ℝ) + beta) + (j : ℝ) * q := by
        rw [mul_add, hquot]
  have hz' : Y - A - (((j : ℝ) / h) * ((t : ℝ) + beta) + (j : ℝ) * q) = z := by
    rw [hLR] at hz
    rw [hsplit] at hz
    exact hz
  let m : ℤ := -(z + (j : ℤ) * q)
  have hcarry : Y = A + ((j : ℝ) / h) * ((t : ℝ) + beta) - m := by
    dsimp [m]
    push_cast
    linarith [hz']
  have hmbounds := progression_carry_mem_Icc hh hj t ht0 hth beta A Y
    m hbeta hA hY hcarry
  exact ⟨t, m, ht0, hth, rfl, hmbounds.1, hmbounds.2, hcarry⟩

end OAI.QuantitativeVanDerWaerden


