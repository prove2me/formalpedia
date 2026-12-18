-- Prove2me | Definitions.hex_b5.hex_2e.Def_DoubleDiagonal_SingleGlobal
-- name    : DoubleDiagonal_SingleGlobal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:25.436729+00:00
-- url     : https://prove2.me/theorems/b52ea008-fc65-50d9-b205-7531ad4489d8
-- title:
--   Single-type model: global steady states and the true treatment effect GTE(ε)
-- statement:
--   Under Assumption 2 (one customer and one listing type, $\mu=\tau=1$, unit listing mass, outside option $a$, propensity $1$ under control and $1+\varepsilon$ under treatment), $s$ is a global steady state with propensity $\kappa$ when $0\le s\le1$ and $1-s=\kappa s/(a+\kappa s)$. `globalSteadyState a κ` is a chosen such $s$ (the paper asserts uniqueness; Lemmas 3–4 identify it); $\hat s_C=$ `globalSteadyState a 1`, $\hat s_T(\varepsilon)=$ `globalSteadyState a (1+ε)`, and $GTE(\varepsilon)=(1+\varepsilon)\hat s_T/(a+(1+\varepsilon)\hat s_T)-\hat s_C/(a+\hat s_C)$ (27). No closed form is used in the definition.
-- source:
--   arXiv:2610.41294v1, Assumption 2 and Section 7.1, equations (22)-(27), pp. 9-10 (PDF 9-10)

import Mathlib

/-!
# Global steady states and the true treatment effect in the single-type model
(Chawla–Syrgkanis, Assumption 2 and §7.1)

arXiv:2610.41294v1, Assumption 2 (pp. 9–10), (22)–(27), p. 10.  Under Assumption 2 there is one
customer type and one listing type, `μ = τ = 1`, the listing mass is `1`, the outside option is
`a`, and the propensity is `1` under control and `1 + ε` under treatment.  A global steady state
with propensity `κ` is an available mass `s ∈ [0, 1]` with inflow `1 − s` equal to the booking
rate `κ s / (a + κ s)` (the steady-state condition (4) with the choice probability (22)).
-/

namespace DoubleDiagonal

/-- `s` is a steady state of the single-type market with outside option `a` when every customer
and every listing face the propensity `κ`: `0 ≤ s ≤ 1` and `1 − s = κ s / (a + κ s)`
((23) for `κ = 1`, (25) for `κ = 1 + ε`, p. 10). -/
def IsGlobalSteadyState (a κ s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ 1 - s = κ * s / (a + κ * s)

/-- The global steady state with propensity `κ`: a chosen `s` with `IsGlobalSteadyState a κ s`
(the paper's steady state is unique, §3.3 and Lemmas 3–4; this is a choice, not a closed
form). -/
noncomputable def globalSteadyState (a κ : ℝ) : ℝ :=
  Classical.epsilon (IsGlobalSteadyState a κ)

/-- `ŝ_C`, the global-control steady state (propensity `1`), §7.1, p. 10. -/
noncomputable def hatSC (a : ℝ) : ℝ := globalSteadyState a 1

/-- `ŝ_T(ε)`, the global-treatment steady state (propensity `1 + ε`), §7.1, p. 10. -/
noncomputable def hatST (a ε : ℝ) : ℝ := globalSteadyState a (1 + ε)

/-- The true treatment effect (27), p. 10:
`GTE(ε) = (1+ε) ŝ_T / (a + (1+ε) ŝ_T) − ŝ_C / (a + ŝ_C)`. -/
noncomputable def gteEps (a ε : ℝ) : ℝ :=
  (1 + ε) * hatST a ε / (a + (1 + ε) * hatST a ε) - hatSC a / (a + hatSC a)

end DoubleDiagonal


