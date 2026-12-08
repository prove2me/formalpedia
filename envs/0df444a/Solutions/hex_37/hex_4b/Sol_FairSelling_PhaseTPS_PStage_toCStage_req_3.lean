-- Prove2me | solution 3 for FairSelling.PhaseTPS.PStage.toCStage_req
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:46.499696+00:00
-- url     : https://prove2.me/submissions/dd799aa5-a832-488c-84f4-695d8f0597a3

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_35.hex_45.Def_RequestProject_TPSSefxPhase
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PhaseTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PhaseTPS.PStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)
theorem solution (s : PStage G n) (j : Fin n) :
    (s.toCStage).req v p eps j = s.req v p eps j := by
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
  | (try unfold s.toCStage; try unfold req; try unfold eps; first | rfl | omega | ring | norm_num | simp_all | grind)
