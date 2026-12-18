-- Prove2me | Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
-- name    : BudgetWelfare_NamedMechanisms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:55.202486+00:00
-- url     : https://prove2.me/theorems/e5405703-dd3c-5a94-ada8-d08857bc3c1a
-- title:
--   The moving-phantom mechanisms of Table 1: Constant, GreedyMax, Fan, IndependentMarkets, Ladder, PiecewiseUniform, Util
-- statement:
--   The phantom systems of Table 1 (for $n$ voters, phantom $k \in \{0,\dots,n\}$, time $t \in [0,1]$):
--   - **Constant**: $f_k(t) = t$;
--   - **GreedyMax**: $f_k(t) = t\cdot\min(1, n-k)$;
--   - **Fan**: $f_k(t) = \min(\frac{n-k}{n}, t)$;
--   - **IndependentMarkets**: $f_k(t) = t\cdot\frac{n-k}{n}$;
--   - **Ladder**: $f_k(t) = \max(t - \frac kn, 0)$;
--   - **PiecewiseUniform**: for $t < \frac12$, $f_k(t) = \frac{4t(n-k)}{n} - 2t$ if $\frac kn \le \frac12$ and $0$ otherwise; for $t \ge \frac12$, $f_k(t) = \frac{(n-k)(3-2t)}{n} - 2 + 2t$ if $\frac kn \le \frac12$ and $\frac{(n-k)(2t-1)}{n}$ otherwise;
--   - **Util**: $f_k(t) = \max(0, \min(1, t(n+1) - k))$.
--
--   Each named mechanism is the moving-phantom mechanism $A^F$ of its family.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Appendix B.1, Table 1, pp. 37–38 (PDF pp. 38–39); §4, p. 17 (PDF p. 18)

import Mathlib
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom

namespace BudgetWelfare

/-! Table 1 (Appendix B.1, pp. 37–38, PDF pp. 38–39) and §4, p. 17 (PDF p. 18): the phantom
systems of the named moving-phantom mechanisms. In each family `F n k t = f_k(t)` for `n` voters,
phantom `k ∈ {0, …, n}` and time `t ∈ [0,1]`. -/

/-- **Constant**: `f_k(t) = t`; normalization is reached when all phantoms are at `1/m`, so the
output is uniform (§4, p. 17, PDF p. 18; Table 1, PDF p. 38). -/
def constantFamily (_n _k : ℕ) (t : ℝ) : ℝ := t

/-- **GreedyMax** [de Berg et al., 2026]: `f_k(t) = t · min(1, n − k)` (Table 1, PDF p. 38). -/
def greedyMaxFamily (n k : ℕ) (t : ℝ) : ℝ := t * min 1 ((n : ℝ) - k)

/-- **Fan**: `f_k(t) = min((n − k)/n, t)` (§4, p. 17, PDF p. 18; Table 1, PDF p. 38). -/
noncomputable def fanFamily (n k : ℕ) (t : ℝ) : ℝ := min (((n : ℝ) - k) / n) t

/-- **IndependentMarkets** [Freeman et al., 2021]: `f_k(t) = t · (n − k)/n` (Table 1,
PDF p. 38). -/
noncomputable def independentMarketsFamily (n k : ℕ) (t : ℝ) : ℝ := t * (((n : ℝ) - k) / n)

/-- **Ladder** [Freeman and Schmidt-Kraepelin, 2024]: `f_k(t) = max(t − k/n, 0)` (Table 1,
PDF p. 39). -/
noncomputable def ladderFamily (n k : ℕ) (t : ℝ) : ℝ := max (t - (k : ℝ) / n) 0

/-- **PiecewiseUniform** [Caragiannis et al., 2024] (Table 1, PDF p. 39): for `t < 1/2`,
`f_k(t) = 4t(n−k)/n − 2t` if `k/n ≤ 1/2` and `0` if `k/n > 1/2`; for `t ≥ 1/2`,
`f_k(t) = (n−k)(3−2t)/n − 2 + 2t` if `k/n ≤ 1/2` and `(n−k)(2t−1)/n` if `k/n > 1/2`. -/
noncomputable def piecewiseUniformFamily (n k : ℕ) (t : ℝ) : ℝ :=
  if t < 1 / 2 then
    (if (k : ℝ) / n ≤ 1 / 2 then 4 * t * ((n : ℝ) - k) / n - 2 * t else 0)
  else
    (if (k : ℝ) / n ≤ 1 / 2 then ((n : ℝ) - k) * (3 - 2 * t) / n - 2 + 2 * t
     else ((n : ℝ) - k) * (2 * t - 1) / n)

/-- **Util** [Freeman et al., 2021]: `f_k(t) = max(0, min(1, t(n + 1) − k))` (Table 1,
PDF p. 39): the phantoms move consecutively from zero to one. -/
def utilFamily (n k : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (t * ((n : ℝ) + 1) - k))

/-- The mechanism **Constant**. -/
noncomputable def constantMech : Mechanism := movingPhantom constantFamily
/-- The mechanism **GreedyMax**. -/
noncomputable def greedyMax : Mechanism := movingPhantom greedyMaxFamily
/-- The mechanism **Fan**. -/
noncomputable def fan : Mechanism := movingPhantom fanFamily
/-- The mechanism **IndependentMarkets**. -/
noncomputable def independentMarkets : Mechanism := movingPhantom independentMarketsFamily
/-- The mechanism **Ladder**. -/
noncomputable def ladder : Mechanism := movingPhantom ladderFamily
/-- The mechanism **PiecewiseUniform**. -/
noncomputable def piecewiseUniform : Mechanism := movingPhantom piecewiseUniformFamily
/-- The mechanism **Util**. -/
noncomputable def util : Mechanism := movingPhantom utilFamily

end BudgetWelfare


