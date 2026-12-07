-- Prove2me | solution 2 for FairSelling.PhaseTPS.PStage.toCStage_req
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:37:13.618645+00:00
-- url     : https://prove2.me/submissions/61159203-4624-4f64-9f47-fa06f72a876f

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
