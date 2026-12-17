-- Prove2me | Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
-- name    : TargetingNoTransfers_TwoGoods
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:39:49.432484+00:00
-- url     : https://prove2.me/theorems/80a401e9-5f07-5e81-9d39-4ec56597f4d2
-- title:
--   Two goods (Section 8): threshold rules $x_z$, supply use $\varphi(z)$, welfare $w(z)$ and the three-option menu (9)
-- statement:
--   With $N=2$ and types $\theta=(1-t,t)$:
--   * the threshold rule $x_z(1-t,t)=(z,0)$ for $t<z$ and $(0,1-z)$ for $t\ge z$ (6);
--   * $\varphi(z)=\big(z\,P(\Theta_2\le z),\,(1-z)\,P(\Theta_2\ge z)\big)$ and $w(z)=E\big[\lambda(\Theta)\max\{z\Theta_1,(1-z)\Theta_2\}\big]$, $\Theta\sim G$;
--   * the menu (9): $\{r_1\text{ of good }1\}$, $\{r_2\text{ of good }2\}$, $\{b_1\text{ of good 1 and }b_2\text{ of good }2\}$.
--
--   **Formalization Note** Goods are indexed $0,1$, so the paper's $\theta_2$ is the coordinate with index $1$.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Section 8, (6)–(9), p. 22

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_02.hex_db.Def_TargetingNoTransfers_Primitives

open MeasureTheory

namespace TargetingNoTransfers

/-!
# Two goods (Section 8): threshold rules `x_z`, supply use `φ(z)`, welfare `w(z)`

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Section 8 (p. 22), (6)–(9).

**Formalization Note.**
* `N = 2`; goods are `Fin 2` (`0` is the paper's good 1, `1` its good 2), so the paper's `θ_2`
  is `θ 1` and the type `(1 − t, t)` is `mk ![1 - t, t]`.
* `φ(z) = (z P(Θ₂ ≤ z), (1 − z) P(Θ₂ ≥ z))` and `w(z) = E[λ(Θ) max{zΘ₁, (1 − z)Θ₂}]` with
  `Θ ∼ G`; the threshold rule `x_z` is (6).
* `menu3 r₁ r₂ b₁ b₂` is the menu (9): `{r₁ of good 1}, {r₂ of good 2}, {b₁ of good 1 and b₂ of
  good 2}`.
-/

/-- The threshold rule `x_z` (6): `(z, 0)` if `t < z`, `(0, 1 − z)` if `t ≥ z`, at `θ = (1 − t, t)`. -/
noncomputable def thresholdRule (z : ℝ) (θ : Pt 2) : Pt 2 :=
  if θ 1 < z then mk ![z, 0] else mk ![0, 1 - z]

/-- `φ(z) = (z P(Θ₂ ≤ z), (1 − z) P(Θ₂ ≥ z))`. -/
noncomputable def phi2 (P : Primitives 2) (z : ℝ) : Pt 2 :=
  mk ![z * (P.G {θ | θ 1 ≤ z}).toReal, (1 - z) * (P.G {θ | z ≤ θ 1}).toReal]

/-- `w(z) = E[λ(Θ) max{z Θ₁, (1 − z) Θ₂}]`. -/
noncomputable def w2 (P : Primitives 2) (z : ℝ) : ℝ :=
  ∫ θ, P.lam θ * max (z * θ 0) ((1 - z) * θ 1) ∂P.G

/-- The three-option menu (9). -/
def menu3 (r₁ r₂ b₁ b₂ : ℝ) : Set (Pt 2) := {mk ![r₁, 0], mk ![0, r₂], mk ![b₁, b₂]}

end TargetingNoTransfers


