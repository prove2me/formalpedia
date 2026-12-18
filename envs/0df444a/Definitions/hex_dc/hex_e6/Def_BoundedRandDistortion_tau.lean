-- Prove2me | Definitions.hex_dc.hex_e6.Def_BoundedRandDistortion_tau
-- name    : BoundedRandDistortion_tau
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:09.064059+00:00
-- url     : https://prove2.me/theorems/dce6237d-0520-520b-a896-840108808d99
-- title:
--   The threshold $\tau$ of Section 5
-- statement:
--   For a lottery $D$, a biased vector $x$ and $\varepsilon\ge0$: $\tau=\inf\{t\ge0:P(I_t^c)\le\varepsilon\}$ where $P(I_t^c)$ is the mass of $\{k:x_k>t\}$. For $\varepsilon\ge0$ the set is nonempty and bounded below and the infimum is a minimum.
-- source:
--   arXiv:2602.08871v2, Section 5, PDF p. 25

import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector

set_option autoImplicit false

noncomputable section

open scoped Classical BigOperators

namespace BoundedRandDistortion

variable {C : Type*} [Fintype C]

/-- `P(I_t^c)`, the mass `D` puts on `{k : x_k > t}`. -/
def tailMass (B : BiasedVector C) (D : C → ℝ) (t : ℝ) : ℝ :=
  mass D (Finset.univ.filter fun k => t < B.x k)

/-- `τ = inf {t ≥ 0 : P(I_t^c) ≤ ε} = min {t ≥ 0 : P(I_t^c) ≤ ε}` (Section 5, PDF p. 25).
For `ε ≥ 0` the set is nonempty (it contains every `t ≥ max_k x_k`) and bounded below by `0`;
the tail mass is a right-continuous step function of `t`, so the infimum is attained. -/
def tau (B : BiasedVector C) (D : C → ℝ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ tailMass B D t ≤ ε}

end BoundedRandDistortion


