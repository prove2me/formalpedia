-- Prove2me | solution 4 for OAI.SevenEighths.CubicSieve.squaredNorm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:12:40.56197+00:00
-- url     : https://prove2.me/submissions/6cc5a2ff-e8c3-4b74-b0b4-8f767d2b8f6f

import Definitions.hex_28.hex_fe.Def_OAI_NumberTheory_DirichletL_CubicSieve_Operator
import Mathlib.Tactic.Positivity
import Definitions.hex_9c.hex_9b.Def_OAI_NumberTheory_DirichletL_CubicSieve_Blocks
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.CubicSieve
open scoped BigOperators
noncomputable section
variable {a b n : Type*} [Fintype a] [Fintype b] [Fintype n]
  [DecidableEq n]
theorem solution (A : Matrix a n ℂ) : 0 ≤ squaredNorm A := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
