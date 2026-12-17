-- Prove2me | Definitions.hex_f3.hex_3e.Def_SmallBufferQueues_IsStable
-- name    : SmallBufferQueues_IsStable
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:54.719999+00:00
-- url     : https://prove2.me/theorems/f33ea16d-87b2-50f2-85c8-d89233134342
-- title:
--   Definition 1 — stable system: expected packets in the system bounded uniformly in time
-- statement:
--   Definition 1: the system with a schedule, started in $x_0$, is stable if there is a constant $C<\infty$ (independent of time) with $\mathbb E[\text{number of packets in the queues and buffers at time } t]\le C$ for every $t$.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Definition 1, p. 4

import Mathlib
import Definitions.hex_ba.hex_0c.Def_SmallBufferQueues_traj
import Definitions.hex_ec.hex_c6.Def_SmallBufferQueues_pathLaw

/-!
arXiv:2502.08898v2, Definition 1, p. 4.
-/

namespace SmallBufferQueues

open MeasureTheory
open scoped ENNReal NNReal

/-- Definition 1 (p. 4): the system with schedule `π`, started in `x₀`, is stable if the expected
number of packets waiting to be sent or served (in the queues and in the buffers) is bounded by a
constant at all times: one finite `C`, not depending on `t`, bounds the expectation at every `t`.

Formalization Note: the expectation is the lower Lebesgue integral of the `ℕ`-valued count with
values in `ℝ≥0∞`, so no integrability side condition is involved. -/
def IsStable {n m : ℕ} (S : System n m) (π : Policy n m) (x₀ : State n m) : Prop :=
  ∃ C : ℝ≥0, ∀ t : ℕ, ∫⁻ ω, ((traj S π x₀ ω t).packets : ℝ≥0∞) ∂(pathLaw n m) ≤ C

end SmallBufferQueues


