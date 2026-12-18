-- Prove2me | Definitions.hex_23.hex_04.Def_StratMisrep_Qn
-- name    : StratMisrep_Qn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:17.439322+00:00
-- url     : https://prove2.me/theorems/23046b47-9de8-5b0d-b5b9-5ce51ec93e6a
-- title:
--   The allocation $Q_n$ of the proof of Theorem 3
-- statement:
--   For $k = 1$ and a threshold $\hat\theta_n$: $Q_n(\theta) = Q_{E,n}(\theta)$ if $\theta \le \hat\theta_n$ and $Q_n(\theta) = \eta(\theta - \hat\theta_n) + Q_{E,n}(\hat\theta_n)$ if $\theta > \hat\theta_n$. (The paper chooses $\hat\theta_n$ with $E_{\theta\sim F}[Q_n(\theta)] = 1/n$; Lemma 9 takes that as a hypothesis.)
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, proof of Theorem 3, p. 34

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE

namespace StratMisrep

/-- The allocation **`Q_n`** of the proof of Theorem 3 (arXiv:2603.04173v1, p. 34), for `k = 1`
and a threshold `θ̂_n`: `Q_n(θ) = Q_{E,n}(θ)` if `θ ≤ θ̂_n` and
`Q_n(θ) = η·(θ − θ̂_n) + Q_{E,n}(θ̂_n)` if `θ > θ̂_n`. (The paper picks `θ̂_n` with
`E_{θ∼F}[Q_n(θ)] = 1/n`; that condition is a hypothesis of Lemma 9.) -/
noncomputable def Qn (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n : ℕ) (θhat θ : ℝ) : ℝ :=
  if θ ≤ θhat then QE D n 1 θ else η * (θ - θhat) + QE D n 1 θhat

end StratMisrep


