-- Prove2me | Definitions.hex_c8.hex_a3.Def_StratMisrep_Replica
-- name    : StratMisrep_Replica
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:07.941548+00:00
-- url     : https://prove2.me/theorems/c8a3ec0c-e0df-50f2-8797-42f46c7076b7
-- title:
--   Large-scale economy: cutoff type $\theta_c$ and $Q_{E,z}$
-- statement:
--   The economy with $n$ agents and $0 < k < n$ items replicated $z$ times has $zn$ agents and $zk$ items. The cutoff type $\theta_c$ satisfies $\Pr[\theta \ge \theta_c] = k/n$ (unique since $f > 0$), and
--   $$Q_{E,z}(\theta) = \sum_{j=0}^{zk-1} \binom{zn-1}{j} (1-F(\theta))^j F(\theta)^{zn-1-j}$$
--   is the efficient rule of the $(zn, zk)$ economy.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Section 4.2, pp. 16–17; p. 37

import Mathlib
import Definitions.hex_62.hex_26.Def_StratMisrep_QE

namespace StratMisrep

/-- The **cutoff type** `θ_c` of the large-scale economy (arXiv:2603.04173v1, Section 4.2,
p. 17): `Pr[θ ≥ θ_c] = k/n`. (Since `f > 0` on `Θ` it is unique.) -/
def IsCutoff (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (θc : ℝ) : Prop :=
  θc ∈ Set.Icc D.lo D.hi ∧ (D.law (Set.Ici θc)).toReal = (k : ℝ) / n

/-- The efficient interim allocation **`Q_{E,z}`** of the economy with `z·n` agents and `z·k`
items (p. 37): `Q_{E,z}(θ) = Σ_{j=0}^{zk−1} C(zn−1, j)(1 − F(θ))^j F(θ)^{zn−1−j}`, i.e. `Q_E` of
the `(zn, zk)` model. -/
noncomputable def QEz (D : CHMSPricing.SpmMatroid.ValueDist) (n k z : ℕ) (θ : ℝ) : ℝ :=
  QE D (z * n) (z * k) θ

end StratMisrep


