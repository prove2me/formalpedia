-- Prove2me | Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP
-- name    : SmallBufferQueues_HasLowRegretWHP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:03.957758+00:00
-- url     : https://prove2.me/theorems/d52e8ff2-2255-5b8b-b6f2-97a1916e2b07
-- title:
--   Low regret with high probability, per period and conditional on the period's start
-- statement:
--   Queue $i$ has low regret with high probability (p. 7: for every $\eta>0$ there is a sublinear bound $\epsilon(T)=o(T)$ with $\Pr[R_T\le\epsilon(T)]>1-\eta$), read per period as the proof of Theorem 1 uses it: for every $\eta>0$ there is $\epsilon(T)=o(T)$ such that for every period length $T$ and every period $[kT,(k+1)T)$, $\Pr[R_{[kT,(k+1)T)}\le\epsilon(T)\mid\mathcal F_{kT}]>1-\eta$ almost surely.
-- source:
--   Abel et al., Learning in Strategic Queuing Systems with Small Buffers, arXiv:2502.08898v2, p. 7 (definition of low regret with high probability)

import Mathlib
import Definitions.hex_11.hex_7f.Def_SmallBufferQueues_regret
import Definitions.hex_ea.hex_6b.Def_SmallBufferQueues_history
import Definitions.hex_ec.hex_c6.Def_SmallBufferQueues_pathLaw

/-!
arXiv:2502.08898v2, p. 7: "low regret with high probability", applied per period of length `T`.
-/

namespace SmallBufferQueues

open MeasureTheory Filter Asymptotics

/-- Queue `i` has low regret with high probability (p. 7: "for every η > 0, there exists a
sublinear bound ϵ(T) = o(T) such that Pr[R_T ≤ ϵ(T)] > 1 − η"), read per period as the proof of
Theorem 1 uses it (Condition 3, Lemma 5): for every `η > 0` there is `ϵ` with `ϵ(T) = o(T)` such
that for every period length `T` and every period `[kT, (k+1)T)` of the partition of time into
consecutive `T`-periods, conditionally on the history at the period's start, the regret of queue
`i` over the period is at most `ϵ(T)` with probability greater than `1 − η` (almost surely). -/
def HasLowRegretWHP {n m : ℕ} (S : System n m) (π : Policy n m) (x₀ : State n m) (i : Fin n) :
    Prop :=
  ∀ η : ℝ, 0 < η → ∃ ε : ℕ → ℝ, ε =o[atTop] (fun T : ℕ => (T : ℝ)) ∧
    ∀ T k : ℕ, ∀ᵐ ω ∂(pathLaw n m),
      1 - η < ((pathLaw n m)[({ω' | regret S π x₀ i (k * T) T ω' ≤ ε T}).indicator
        (fun _ => (1 : ℝ)) | history n m (k * T)]) ω

end SmallBufferQueues


