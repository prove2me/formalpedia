-- Prove2me | solution 1 for JezernikReineke2026.eps_lt_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:25:59.71488+00:00
-- url     : https://prove2.me/submissions/60557298-36bd-4cf8-bcbf-0bc47628fb13

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open Module Filter Topology
open JezernikReineke2026

theorem solution (k : ℕ) (hk : 2 ≤ k) : 0 < epsOpt k ∧ epsOpt k < 1 ∧ 1 < epsHat k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ (k : ℝ) ^ 2 - 2 * k + 5 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hs : Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) ^ 2 = (k : ℝ) ^ 2 - 2 * k + 5 := Real.sq_sqrt hpos
  have h0 := Real.sqrt_nonneg ((k : ℝ) ^ 2 - 2 * k + 5)
  set s := Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5)
  have h1 : s < k + 1 := by nlinarith
  have h2 : (k : ℝ) - 1 < s := by nlinarith
  unfold epsHat epsOpt
  refine ⟨by linarith, by linarith, by linarith⟩
