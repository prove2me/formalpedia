-- Prove2me | solution 2 for WeightedCache3SUMRefinement_e1ae71d.WeightedCache.concrete_cost_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:29:43.708398+00:00
-- url     : https://prove2.me/submissions/524136ea-f999-4662-89cd-6469ecb2beac

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_79.hex_ea.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Cache
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open WeightedCache3SUMRefinement_e1ae71d.WeightedCache
open Finset
theorem solution : Monotone (![0, 1369, 2740] : Fin 3 → ℕ) := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | exact mul_self_nonneg _
  | (simp only [← sq]; positivity)
  | fun_prop
  | grind
  | aesop
