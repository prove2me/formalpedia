-- Prove2me | solution 2 for NRR.EMP.addConstWeight_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:05.824506+00:00
-- url     : https://prove2.me/submissions/a2fab262-d663-4f82-bae4-54c183ebab8c

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution (w : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    addConstWeight w c i = w i + c := by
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
  | (try unfold addConstWeight; first | rfl | simp_all | ring | omega | grind | aesop)
