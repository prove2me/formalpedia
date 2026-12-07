-- Prove2me | solution 2 for FairChores.cbarSum_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:46.199709+00:00
-- url     : https://prove2.me/submissions/1383f737-dbd9-4459-be77-b2b8c6a7a134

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
