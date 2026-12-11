-- Prove2me | Definitions.hex_12.hex_44.Def_TGRZ_CGridA0
-- name    : TGRZ_CGridA0
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T10:45:09.194793+00:00
-- url     : https://prove2.me/theorems/1244e14e-d31a-5581-a79a-eee2d29bcf03
-- title:
--   SmallCGrid part 0: grid defs beta, G, squarefree test, bounds
-- statement:
--   Definitions for the kernel-checked grid of [H,(2.22)]: beta(a,u), G(a), the squarefreeness test sqf, and the integer bounds c5/bup/tm.

import Mathlib
import Definitions.hex_8a.hex_07.Def_TGRZ_TG15a_LiouCore
open scoped BigOperators
open Finset Real
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim
noncomputable def betaf (a : ℝ) (u : ℕ) : ℝ :=
  if 2 * Real.log u < a then min (5 / 3) (0.99 / (a - 2 * Real.log u)) else 5 / 3

/-- The grid sum `G(a)`. -/

noncomputable def Gs (a : ℝ) : ℝ :=
  ∑ u ∈ Icc 1 3000, |(μ u : ℝ)| / (u * u : ℕ) * betaf a u + 5 / 3 / (3000 + 1 / 2)

namespace CGrid

open TernaryGoldbach.Prelim.LogWalk

theorem betaf_nonneg' (a : ℝ) (u : ℕ) : 0 ≤ betaf a u := by
  unfold betaf; split_ifs with h
  · exact le_min (by norm_num) (div_nonneg (by norm_num) (by linarith))
  · norm_num

/-- Trial division by the squares `d²`, `2 ≤ d ≤ 55`. -/

def sqf (v : ℕ) : Bool := (List.range' 2 54).all (fun d => v % (d * d) != 0)

theorem moebius_zero_of_sqf {v : ℕ} (h : sqf v = false) : μ v = 0 := by
  have hn : ¬ (∀ d ∈ List.range' 2 54, v % (d * d) ≠ 0) := by
    intro hall
    have : sqf v = true := by
      unfold sqf; rw [List.all_eq_true]; intro d hd; simpa using hall d hd
    rw [h] at this; exact Bool.false_ne_true this
  push Not at hn
  obtain ⟨d, hd, hmod⟩ := hn
  rw [List.mem_range'_1] at hd
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsq
  have := hsq d (Nat.dvd_of_mod_eq_zero hmod)
  rw [Nat.isUnit_iff] at this
  omega

/-- `⌈x/y⌉`. -/

def cdiv (x y : ℕ) : ℕ := (x + y - 1) / y

theorem cdiv_ge (x y : ℕ) (hy : 0 < y) : (x : ℝ) / y ≤ (cdiv x y : ℝ) := by
  unfold cdiv
  have h1 := Nat.div_add_mod (x + y - 1) y
  have h2 := Nat.mod_lt (x + y - 1) hy
  have h3 : x ≤ y * ((x + y - 1) / y) := by omega
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ hy']
  have : (x : ℝ) ≤ (y : ℝ) * (((x + y - 1) / y : ℕ) : ℝ) := by exact_mod_cast h3
  linarith

def c5 (v : ℕ) : ℕ := cdiv (5 * 10 ^ 15) (3 * v * v)

/-- An upper bound for `10¹⁵ β(A/1000, v)/v²`, given `10³⁰ log v ≤ Lh`. -/

def bup (A Lh v : ℕ) : ℕ :=
  if 2000 * Lh < A * 10 ^ 30 then
    min (c5 v) (cdiv (990 * 10 ^ 30 * 10 ^ 15) ((A * 10 ^ 30 - 2000 * Lh) * v * v))
  else c5 v

def tm (A Lh v : ℕ) : ℕ := if sqf v then bup A Lh v else 0

end CGrid
end TernaryGoldbach.Prelim


