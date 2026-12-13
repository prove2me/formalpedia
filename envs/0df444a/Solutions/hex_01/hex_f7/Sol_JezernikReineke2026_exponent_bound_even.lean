-- Prove2me | solution 1 for JezernikReineke2026.exponent_bound_even
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:12:20.816277+00:00
-- url     : https://prove2.me/submissions/7379b291-9dad-4fe6-9355-8b2b15496bdf

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (k : ℕ) (hk : 2 ≤ k) (d r : ℕ) (hr : (r : ℤ) ≤ ⌊epsOpt k * d⌋) :
    Eform k (2 * d) d (d + r) ≤
      -(Int.fract (epsOpt k * d) + ((⌊epsOpt k * d⌋ : ℝ) - r)) * (epsHat k - epsOpt k) * d := by
  have hS : (0:ℝ) ≤ (k:ℝ) ^ 2 - 2 * k + 5 := by nlinarith [sq_nonneg ((k:ℝ) - 1)]
  have hs2 : Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) ^ 2 = (k:ℝ) ^ 2 - 2 * k + 5 := Real.sq_sqrt hS
  have hs0 : 0 ≤ Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) := Real.sqrt_nonneg _
  have hP : epsOpt k ^ 2 - (k + 1) * epsOpt k + ((k:ℝ) - 1) = 0 := by
    unfold epsOpt; nlinarith [hs2]
  have hHat : epsHat k = (k:ℝ) + 1 - epsOpt k := rfl
  have hgap : epsHat k - epsOpt k = Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) := by
    rw [hHat]; unfold epsOpt; ring
  have hx : Int.fract (epsOpt k * d) + ((⌊epsOpt k * d⌋ : ℝ) - r) = epsOpt k * d - r := by
    rw [Int.fract]; ring
  rw [hx, hgap]
  unfold Eform
  rw [hgap.symm, hHat]
  push_cast
  nlinarith [sq_nonneg (epsOpt k * d - r), hP, sq_nonneg (d:ℝ)]


