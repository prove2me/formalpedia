-- Prove2me | Definitions.hex_b3.hex_4a.Def_SmoothEntropyHT_SubnormalizedSmoothing
-- name    : SmoothEntropyHT_SubnormalizedSmoothing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:53.001982+00:00
-- url     : https://prove2.me/theorems/b34a995b-6750-5585-b1bc-9e7d39133280
-- title:
--   Purified distance $d_p$ and the subnormalized smoothing $\tilde D^\varepsilon_{\max}$ (Sec. VI)
-- statement:
--   Sec. VI (p. 16), the smoothing convention of [43], distinct from Definition 2:
--
--   * the **purified distance** of subnormalized states, $d_p(\rho,\sigma)=\sqrt{1-[F(\rho,\sigma)+\sqrt{(1-\operatorname{Tr}\rho)(1-\operatorname{Tr}\sigma)}]^2}$;
--   * $\tilde D^\varepsilon_{\max}(\rho\|\sigma)=\inf\{D_{\max}(\bar\rho\|\sigma):\bar\rho\ge0,\operatorname{Tr}\bar\rho\le1,d_p(\rho,\bar\rho)\le\varepsilon\}$.
--
--   **Formalization Note** Values in `EReal` ($\inf\emptyset=+\infty$). $F$ and $D_{\max}$ are those of `SmoothEntropyHT.Divergences`.
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Sec. VI, p. 16

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix
open scoped ComplexOrder

namespace SmoothEntropyHT

/-!
# Purified distance and the subnormalized smoothing `D̃^ε_max`

Datta, Mosonyi, Hsieh, Brandão, arXiv:1106.3089v4, Sec. VI, p. 16 (also Remark 3, p. 4).
This is the smoothing of [43]; it is distinct from the paper's `D^ε_max` (Definition 2), which
smooths over normalized states in the `d_op`-ball.
-/

variable {d : Type} [Fintype d] [DecidableEq d]

/-- p. 16: the purified distance of subnormalized states,
`d_p(ρ, σ) = √(1 − [F(ρ, σ) + √((1 − Tr ρ)(1 − Tr σ))]²)`. -/
noncomputable def purifiedDist (ρ σ : Matrix d d ℂ) : ℝ :=
  Real.sqrt (1 - (fidelity ρ σ + Real.sqrt ((1 - rtr ρ) * (1 - rtr σ))) ^ 2)

/-- p. 16: `D̃^ε_max(ρ‖σ) = inf {D_max(ρ̄‖σ) : ρ̄ ≥ 0, Tr ρ̄ ≤ 1, d_p(ρ, ρ̄) ≤ ε}` (in `EReal`). -/
noncomputable def DsmoothTilde (ε : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  sInf {v : EReal | ∃ ρbar : Matrix d d ℂ, ρbar.PosSemidef ∧ rtr ρbar ≤ 1 ∧
    purifiedDist ρ ρbar ≤ ε ∧ v = Dmax ρbar σ}

end SmoothEntropyHT


