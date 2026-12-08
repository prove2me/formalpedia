-- Prove2me | solution 3 for GJKKL.bnd_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:58.932257+00:00
-- url     : https://prove2.me/submissions/db690a6d-604e-4421-a806-ac29840d1069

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
  | (try unfold aPar; first | rfl | simp_all | ring | omega | grind | aesop)
