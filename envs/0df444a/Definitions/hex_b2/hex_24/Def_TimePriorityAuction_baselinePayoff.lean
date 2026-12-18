-- Prove2me | Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff
-- name    : TimePriorityAuction_baselinePayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:23.469683+00:00
-- url     : https://prove2.me/theorems/b224a134-d626-52fe-8c73-159992116547
-- title:
--   Section 3 baseline Tullock latency contest, its payoffs and symmetric equilibrium
-- statement:
--   $N$ traders choose efforts $k_i\ge0$; trader $i$ wins the opportunity of value $V$ with probability $k_i/(k_i+\sum_{-i}k_{-i})$ and pays $C(k_i)$, so $u_i(k)=V\,k_i/\sum_j k_j-C(k_i)$. $k$ is a symmetric pure-strategy Nash equilibrium when the constant profile $k$ is a Nash equilibrium with strategies in $[0,\infty)$. `baselineValue` is a trader's payoff $V\,k/(Nk)-C(k)$ at the constant profile $k$.
--
--   **Formalization Note.** At the all-zero profile Lean's $0/0=0$ gives win probability $0$.
-- source:
--   arXiv:2512.10094v3, Section 3, pp. 9-10

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE

set_option autoImplicit false

namespace TimePriorityAuction

/-- The baseline latency contest (arXiv:2512.10094v3, Section 3, pp. 9-10): `N` traders, trader
`i` chooses effort `x i ≥ 0` at cost `C (x i)` and wins the opportunity of value `V` with the
Tullock probability `x i / (x i + ∑_{j ≠ i} x j) = x i / ∑_j x j`, so
`u_i(x) = V · x i / ∑_j x j − C (x i)`.
At the all-zero profile Lean's `0 / 0 = 0` makes the win probability `0` (nobody wins). -/
noncomputable def baselinePayoff (N : ℕ) (V : ℝ) (C : ℝ → ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  V * (x i / ∑ j, x j) - C (x i)

/-- `k` is a symmetric pure-strategy Nash equilibrium of the baseline contest: every trader
plays `k ≥ 0` and no trader gains by deviating to any effort `y ≥ 0`. -/
def IsSymBaselineNE (N : ℕ) (V : ℝ) (C : ℝ → ℝ) (k : ℝ) : Prop :=
  IsPureNE (Set.Ici (0 : ℝ)) (baselinePayoff N V C) (fun _ => k)

/-- A trader's payoff when every trader plays `k` (the payoff `u*_i` at a symmetric profile). -/
noncomputable def baselineValue (N : ℕ) (V : ℝ) (C : ℝ → ℝ) (k : ℝ) : ℝ :=
  V * (k / ((N : ℝ) * k)) - C k

end TimePriorityAuction


