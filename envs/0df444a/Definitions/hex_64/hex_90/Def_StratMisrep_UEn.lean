-- Prove2me | Definitions.hex_64.hex_90.Def_StratMisrep_UEn
-- name    : StratMisrep_UEn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:37.453617+00:00
-- url     : https://prove2.me/theorems/649074d0-9fde-5d3d-8c80-d37ac68bdf5b
-- title:
--   $U_{E,n}$: utility of the IC implementation of the winner-take-all rule
-- statement:
--   With $k = 1$ and $n$ agents, $U_{E,n}$ is the interim utility of the incentive-compatible implementation of the efficient allocation $Q_{E,n} = F^{n-1}$ with $U(\underline\theta) = Q_{E,n}(\underline\theta)$, i.e. formula (2) with $\underline u = Q_{E,n}(\underline\theta)$.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, proof of Lemma 8, p. 35

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE
import Definitions.hex_6b.hex_8d.Def_StratMisrep_formula2

namespace StratMisrep

/-- **`U_{E,n}`** (arXiv:2603.04173v1, proof of Lemma 8, p. 35): the interim utility of the
incentive-compatible implementation of the efficient (winner-take-all) allocation
`Q_{E,n} = Q_E` with `n` agents and `k = 1` item, normalized by `U(θ̲) = Q_{E,n}(θ̲)`.

**Formalization Note** Written as formula (2) with `u̲ = Q_{E,n}(θ̲)`; by Proposition 2 this is
the unique utility with that lowest-type value that implements `Q_{E,n}`. -/
noncomputable def UEn (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  formula2 D η (QE D n 1) (QE D n 1 D.lo) θ

end StratMisrep


