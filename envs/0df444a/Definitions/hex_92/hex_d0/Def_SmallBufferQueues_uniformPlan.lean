-- Prove2me | Definitions.hex_92.hex_d0.Def_SmallBufferQueues_uniformPlan
-- name    : SmallBufferQueues_uniformPlan
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:53.93655+00:00
-- url     : https://prove2.me/theorems/92d02a15-5e82-56d7-a318-0d62712386b9
-- title:
--   Theorem 3's uniform random sending plan
-- statement:
--   For one queue facing $k\ge1$ servers: at every step the queue sends its packet to a server chosen uniformly at random (probability $1/k$ each), independently of everything else, using its fresh private uniform number $U$ (server $\min(\lfloor kU\rfloor,k-1)$).
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Theorem 3, p. 8

import Mathlib
import Definitions.hex_e2.hex_16.Def_SmallBufferQueues_Policy

/-!
arXiv:2502.08898v2, Theorem 3, p. 8: the uniform random sending plan.
-/

namespace SmallBufferQueues

/-- Theorem 3's sending plan for one queue facing `k ≥ 1` servers: at every step the queue sends its
packet to a server chosen uniformly at random, independently of everything else. The server is
`⌊k U⌋` (capped at `k - 1`), where `U` is the queue's fresh private uniform number of the step, so
each server has probability `1/k`. -/
noncomputable def uniformPlan (k : ℕ) (hk : 0 < k) : Policy 1 k where
  choose _ _ _ priv _ := ⟨min ⌊(k : ℝ) * (priv 0 : ℝ)⌋₊ (k - 1), by omega⟩

end SmallBufferQueues


