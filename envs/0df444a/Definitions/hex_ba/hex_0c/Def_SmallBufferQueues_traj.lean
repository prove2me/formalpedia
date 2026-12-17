-- Prove2me | Definitions.hex_ba.hex_0c.Def_SmallBufferQueues_traj
-- name    : SmallBufferQueues_traj
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:17.955411+00:00
-- url     : https://prove2.me/theorems/ba0ca3d3-92c6-56b8-94fc-f9811efd929e
-- title:
--   The run of the system under a policy from an initial state
-- statement:
--   Given a policy, an initial state $x_0$ and the randomness $\omega$, the state at the start of step $t$ is obtained by applying the one-step dynamics with the policy's choices for steps $0,\dots,t-1$.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Section 2 (Model), p. 4

import Mathlib
import Definitions.hex_69.hex_41.Def_SmallBufferQueues_step
import Definitions.hex_e2.hex_16.Def_SmallBufferQueues_Policy

/-!
arXiv:2502.08898v2, Section 2 (Model), p. 4: the run of the system under a policy.
-/

namespace SmallBufferQueues

variable {n m : ℕ}

/-- The server choices at step `t` on the path `ω`. -/
noncomputable def choices (S : System n m) (π : Policy n m) (ω : ℕ → Noise n m) (t : ℕ) :
    Fin n → Fin m :=
  π.choose t (fun k => ω k) (arrivalVec S (ω t)) (ω t).privU

/-- `traj S π x₀ ω t`: the state at the start of step `t` (after `t` steps) when the system starts
in `x₀` at time `0` and the randomness is `ω`. -/
noncomputable def traj (S : System n m) (π : Policy n m) (x₀ : State n m) (ω : ℕ → Noise n m) :
    ℕ → State n m
  | 0 => x₀
  | t + 1 => step S (traj S π x₀ ω t) (ω t) (choices S π ω t)

end SmallBufferQueues


