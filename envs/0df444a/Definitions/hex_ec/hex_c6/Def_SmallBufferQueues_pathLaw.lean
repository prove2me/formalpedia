-- Prove2me | Definitions.hex_ec.hex_c6.Def_SmallBufferQueues_pathLaw
-- name    : SmallBufferQueues_pathLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:44.827469+00:00
-- url     : https://prove2.me/theorems/ecc66429-7f3d-5543-9fe4-ec00b98d2a58
-- title:
--   Law of the randomness of a run: independent uniforms across indices and steps
-- statement:
--   The probability law of the randomness of a whole run $\omega=(\omega_0,\omega_1,\dots)$: every coordinate of every step is an independent uniform variable on $[0,1]$. Hence arrivals $B_i^t\sim\mathrm{Bern}(\lambda_i)$ and service successes $\sim\mathrm{Bern}(\mu_j)$ are independent across queues, servers and steps, and the tie-break is uniform among the senders.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, Section 2 (Model), p. 4

import Mathlib
import Definitions.hex_97.hex_ce.Def_SmallBufferQueues_Noise

/-!
arXiv:2502.08898v2, Section 2 (Model), p. 4: the law of the randomness of the whole run.
-/

namespace SmallBufferQueues

open MeasureTheory
open scoped unitInterval

/-- The probability law of the randomness of a whole run, on paths `ω : ℕ → Noise n m`
(`ω t` is the randomness of step `t = 0, 1, …`): every coordinate of every step is an independent
uniform variable on `[0,1]` (the infinite product of the uniform measure). Hence arrivals are
independent `Bern(λ_i)`, service successes independent `Bern(µ_j)`, the tie-break is uniform among
the senders, and everything is independent across queues, servers and steps, as on p. 4. -/
noncomputable def pathLaw (n m : ℕ) : Measure (ℕ → Noise n m) :=
  Measure.infinitePi (fun _ : ℕ => Measure.pi (fun _ : (Fin n ⊕ Fin m ⊕ (Fin m × Fin n) ⊕ Fin n) =>
    (volume : Measure I)))

end SmallBufferQueues


