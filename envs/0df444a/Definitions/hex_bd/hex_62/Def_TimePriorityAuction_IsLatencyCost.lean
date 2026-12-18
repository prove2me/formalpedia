-- Prove2me | Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
-- name    : TimePriorityAuction_IsLatencyCost
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:07.341744+00:00
-- url     : https://prove2.me/theorems/bd628622-8750-5ca7-a8a0-89638f812efb
-- title:
--   Assumption 1, bullets 1-2 — the latency cost class
-- statement:
--   A cost function $C$ (values on $[0,\infty)$ matter) satisfies Assumption 1 (bullets 1-2) when $C\ge0$ on $[0,\infty)$, $C$ is twice differentiable on $[0,\infty)$ (one-sided at $0$), strictly increasing and convex on $[0,\infty)$, and $C'$ is log-convex on $(0,\infty)$ (where $C'>0$).
--
--   **Formalization Note.** The third bullet of Assumption 1 ('if $C$ is not linear, then $C'(0)$ is sufficiently small') is not part of the class; every theorem using the class declares this as a generalization. Linear costs $C(k)=ck$, $c>0$, belong to the class.
-- source:
--   arXiv:2512.10094v3, Assumption 1, p. 9

import Mathlib

set_option autoImplicit false

namespace TimePriorityAuction

/-- Assumption 1, bullets 1-2 (arXiv:2512.10094v3, Section 3, p. 9): the latency cost
`C : ℝ₊ → ℝ₊` is nonnegative, twice differentiable, strictly increasing and convex on `[0, ∞)`,
and has a log-convex first derivative.

Only the values of `C` on `[0, ∞)` matter. Derivatives are taken within `[0, ∞)` (one-sided at
`0`); on `(0, ∞)` they are the ordinary derivatives. A strictly increasing convex `C` has
`C' > 0` on `(0, ∞)`, so the log-convexity of `C'` is stated there as convexity of `log ∘ C'`.
The third bullet of Assumption 1 ("if `C` is not linear, then `C'(0)` is sufficiently small")
is not part of this class. A linear cost `C k = c k` with `c > 0` belongs to the class. -/
def IsLatencyCost (C : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → 0 ≤ C x) ∧
  DifferentiableOn ℝ C (Set.Ici 0) ∧
  DifferentiableOn ℝ (derivWithin C (Set.Ici 0)) (Set.Ici 0) ∧
  StrictMonoOn C (Set.Ici 0) ∧
  ConvexOn ℝ (Set.Ici 0) C ∧
  ConvexOn ℝ (Set.Ioi 0) (fun x => Real.log (derivWithin C (Set.Ici 0) x))

end TimePriorityAuction


