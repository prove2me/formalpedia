-- Prove2me | Definitions.hex_7b.hex_ac.Def_StratMisrep_Valpha
-- name    : StratMisrep_Valpha
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:10.06385+00:00
-- url     : https://prove2.me/theorems/7bac0720-d501-5c4a-a2dc-fe312aead25b
-- title:
--   $V_\alpha(Q)$: the principal's payoff from implementing $Q$ with $U(\underline\theta)=Q(\underline\theta)$
-- statement:
--   For an interim allocation rule $Q$ implementable by a contest,
--   $$V_\alpha(Q) = \sup\{\mathrm{Obj}_\alpha(Q, U) : U(\underline\theta) = Q(\underline\theta),\ (Q, U) \text{ implementable by a contest}\}.$$
--
--   **Formalization Note** Single-agent scale (the objective of $(\hat P_\alpha)$); "implementable by a contest" is the constraint set of $(\hat P_\alpha)$ for the given $(n, k)$.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Section 4.1, p. 16

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

namespace StratMisrep

/-- **`V_α(Q)`** (arXiv:2603.04173v1, Section 4.1, p. 16): for an interim allocation rule `Q`
implementable by a contest with `n` agents and `k` items,
`V_α(Q) = sup{Obj_α(Q, U) : U(θ̲) = Q(θ̲) and (Q, U) is implementable by a contest}`.

**Formalization Note** Single-agent scale: the objective is `obj` (`= Obj_α / n` for a symmetric
contest), and "implementable by a contest" is the constraint set of `(P̂_α)` (`Admissible`). The
set is non-empty for every monotone feasible `Q` (Proposition 2) and bounded above by
`α·θ̄ + (1 − α)`. -/
noncomputable def Valpha (D : CHMSPricing.SpmMatroid.ValueDist) (η α : ℝ) (n k : ℕ) (Q : ℝ → ℝ) : ℝ :=
  sSup {v | ∃ U, U D.lo = Q D.lo ∧ Admissible D η n k Q U ∧ obj D α Q U = v}

end StratMisrep


