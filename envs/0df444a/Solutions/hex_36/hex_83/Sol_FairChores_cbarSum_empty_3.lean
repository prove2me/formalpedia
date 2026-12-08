-- Prove2me | solution 3 for FairChores.cbarSum_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:45:34.338999+00:00
-- url     : https://prove2.me/submissions/70f55f8a-a8c5-420f-a394-4c304a3d08e0

import Mathlib
import Definitions.hex_3c.hex_f4.Def_RequestProject_ChoresModel
set_option autoImplicit true
open scoped BigOperators
open FairChores
variable {T : Type*} [Fintype T] [DecidableEq T]
variable {n : ℕ}
variable {c p : T → ℝ}
omit [Fintype T] [DecidableEq T]
theorem solution (c p : T → ℝ) : cbarSum c p (∅ : Finset T) = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
