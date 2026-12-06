-- Prove2me | Definitions.hex_d1.hex_09.Def_RNotes_PartIII_Chapter06_ZuckermanFiniteMultipliers
-- name    : RNotes_PartIII_Chapter06_ZuckermanFiniteMultipliers
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:00:34.104061+00:00
-- url     : https://prove2.me/theorems/d109c381-dce1-5739-91d7-37d8a4d5e68b
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.ZuckermanFiniteMultipliers
-- statement:
--   Support module `RNotes.PartIII.Chapter06.ZuckermanFiniteMultipliers` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.ZuckermanFiniteMultipliers of the rnote repository at 70aab5fc.

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.ZuckermanFiniteMultipliers
open scoped BigOperators

/-- The floor-sum phase in the source multiplier. The r=0 summand is zero,
so range k agrees with the source's sum from1 to k-1. -/
noncomputable def dedekindPhase (h k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, (r : ℝ) / k *
    ((h : ℝ) * r / k - (Int.floor ((h : ℝ) * r / k) : ℝ) - 1 / 2)

/-- Sills2010 p.2/source PartIII p.204 omega(h,k), with its positive exponent. -/
noncomputable def omega (h k : ℕ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (dedekindPhase h k : ℂ))

/-- The finite inner sum in the explicit Zuckerman overpartition formula.
No infinite-series or coefficient-identification assertion is built into this definition. -/
noncomputable def multiplier (n k : ℕ) : ℂ :=
  ∑ h ∈ Finset.range k, if h.Coprime k then
    omega h k ^ 2 / omega (2 * h) k *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * n * h / k) else 0

theorem dedekindPhase_one (h : ℕ) : dedekindPhase h 1 = 0 := by
  simp [dedekindPhase]

theorem dedekindPhase_one_three : dedekindPhase 1 3 = 1 / 18 := by
  have h1 : Int.floor ((1 : ℝ) / 3) = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have h2 : Int.floor ((2 : ℝ) / 3) = 0 := Int.floor_eq_iff.mpr (by norm_num)
  norm_num [dedekindPhase, Finset.sum_range_succ, h1, h2]

theorem dedekindPhase_two_three : dedekindPhase 2 3 = -(1 / 18) := by
  have h2 : Int.floor ((2 : ℝ) / 3) = 0 := Int.floor_eq_iff.mpr (by norm_num)
  have h4 : Int.floor ((4 : ℝ) / 3) = 1 := Int.floor_eq_iff.mpr (by norm_num)
  norm_num [dedekindPhase, Finset.sum_range_succ, h2, h4]

theorem dedekindPhase_four_three : dedekindPhase 4 3 = 1 / 18 := by
  have h4 : Int.floor ((4 : ℝ) / 3) = 1 := Int.floor_eq_iff.mpr (by norm_num)
  have h8 : Int.floor ((8 : ℝ) / 3) = 2 := Int.floor_eq_iff.mpr (by norm_num)
  norm_num [dedekindPhase, Finset.sum_range_succ, h4, h8]

theorem omega_one (h : ℕ) : omega h 1 = 1 := by
  simp [omega, dedekindPhase_one]

theorem omega_one_three : omega 1 3 = Complex.exp ((Real.pi : ℂ) * Complex.I / 18) := by
  rw [omega, dedekindPhase_one_three]
  congr 1
  push_cast
  ring

theorem omega_two_three : omega 2 3 = Complex.exp (-(Real.pi : ℂ) * Complex.I / 18) := by
  rw [omega, dedekindPhase_two_three]
  congr 1
  push_cast
  ring

theorem omega_four_three : omega 4 3 = omega 1 3 := by
  rw [omega, omega, dedekindPhase_four_three, dedekindPhase_one_three]

theorem ratio_one_three : omega 1 3 ^ 2 / omega 2 3 =
    Complex.exp ((Real.pi : ℂ) * Complex.I / 6) := by
  rw [omega_one_three, omega_two_three, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  norm_num
  ring

theorem ratio_two_three : omega 2 3 ^ 2 / omega 4 3 =
    Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) := by
  rw [omega_four_three, omega_one_three, omega_two_three,
    ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  norm_num
  ring

theorem multiplier_one (n : ℕ) : multiplier n 1 = 1 := by
  simp [multiplier, omega_one]

theorem multiplier_three_exp (n : ℕ) : multiplier n 3 =
    Complex.exp ((Real.pi : ℂ) * Complex.I / 6) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * n / 3) +
    Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) *
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * n / 3) := by
  norm_num [multiplier, Finset.sum_range_succ, show Odd (3 : ℕ) by decide]
  rw [ratio_one_three, ratio_two_three]
  congr 3 <;> ring

end RNotes.PartIII.Chapter06.ZuckermanFiniteMultipliers


