-- Prove2me | solution 2 for GJKKL.bnd_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:15.313029+00:00
-- url     : https://prove2.me/submissions/3085c02b-b13f-4d82-a924-00bd2f69a088

module
public import Definitions.hex_0f.hex_a3.Def_GJKKL_Trajectory_Increments
public import Definitions.hex_62.hex_6f.Def_GJKKL_History_FirstFailure
public import Definitions.hex_25.hex_76.Def_GJKKL_Greedy_Counting
public import Definitions.hex_eb.hex_3c.Def_GJKKL_Trajectory_Tracking
set_option autoImplicit true
@[expose] public section
public section
open GJKKL
open Finset History Pseudorandom
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution (k : ℕ) (dh δ : ℕ → ℝ) (t : ℕ) :
    bnd V k dh δ t = ((k : ℝ) - 1) * (dh t + δ t) ^ 2 / (aPar V k t * (dh t - δ t)) +
      ((dh t - dh (t + 1)) + (δ (t + 1) - δ t)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
