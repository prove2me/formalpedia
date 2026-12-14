-- Prove2me | solution 3 for Csg.CSG.bwInd_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:12.764319+00:00
-- url     : https://prove2.me/submissions/62f5f5b4-5d38-4014-a563-5df562549bb4

import Mathlib
import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Definitions.hex_b1.hex_aa.Def_Csg_BackwardInduction
set_option autoImplicit true
open Csg
open Csg.CSG
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq A1] [DecidableEq A2]
variable (C : CSG S A1 A2)
theorem solution (rFin : S → ℝ) (n : ℕ) (s : S) :
    C.bwInd rFin (n + 1) s = C.stageValue s (C.bwInd rFin n) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold C.bwInd; try unfold rFin; try unfold C.stageValue; first | rfl | omega | ring | norm_num | simp_all | grind)
