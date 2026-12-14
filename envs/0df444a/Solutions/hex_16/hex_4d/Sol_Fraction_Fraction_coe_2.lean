-- Prove2me | solution 2 for Fraction.Fraction_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:31:23.880998+00:00
-- url     : https://prove2.me/submissions/96fd4821-f91e-465b-8003-9b537a05e4e7

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
theorem solution {i n : ℕ} (hn : 0 < n) (hi : i ≤ n) : (Fraction hn hi : ℝ) = (i/n : ℝ) := by
  try intros
  first
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
