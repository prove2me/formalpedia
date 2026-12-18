-- Prove2me | Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
-- name    : BudgetWelfare_UtilProp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:49.123476+00:00
-- url     : https://prove2.me/theorems/8ccb3e06-a1a2-5dde-8b87-bb88146d22f7
-- title:
--   The UtilProp mechanism
-- statement:
--   **UtilProp** is the moving-phantom mechanism induced by $f_k(t) = \max\big(0, \min(\frac{n-k}{n}, t(n+1) - k)\big)$: phantom $k$ moves from $0$ to $\frac{n-k}{n}$, one phantom after another.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.2, p. 8 (PDF p. 9); Table 1, p. 38 (PDF p. 39)

import Mathlib
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom

namespace BudgetWelfare

/-- The phantom family of **UtilProp** (§3.2, p. 8, PDF p. 9; Table 1, p. 38, PDF p. 39):
`f_k(t) = max(0, min((n−k)/n, t(n+1) − k))`, moving each phantom `k` from `0` to `(n−k)/n`
consecutively. `utilPropFamily n k t = f_k(t)` in `F_n`. -/
noncomputable def utilPropFamily (n k : ℕ) (t : ℝ) : ℝ :=
  max 0 (min (((n : ℝ) - k) / n) (t * ((n : ℝ) + 1) - k))

/-- **UtilProp**, the moving-phantom mechanism induced by `utilPropFamily` (§3.2, p. 8,
PDF p. 9). -/
noncomputable def utilProp : Mechanism := movingPhantom utilPropFamily

end BudgetWelfare


