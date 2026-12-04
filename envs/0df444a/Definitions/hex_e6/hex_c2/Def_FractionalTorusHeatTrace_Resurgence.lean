-- Prove2me | Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
-- name    : FractionalTorusHeatTrace_Resurgence
-- status  : Definition
-- author  : @Shiv__0
-- created : 2026-12-01T08:15:05.935063+00:00
-- url     : https://prove2.me/theorems/e6c26999-3ae1-5ee9-858e-0d4ba2da2090
-- title:
--   Epstein zeta, Gevrey expansion coefficients, Mainardi-Wright, and subtracted Mittag-Leffler trace
-- statement:
--   Core definitions for the small-$t$ Epstein-zeta resurgence expansion and the time-fractional trace-class extension on flat tori $\mathbb{T}^d = \mathbb{R}^d / \Lambda$.
--
--   This module defines the lattice **Epstein zeta function** $\zeta_\Lambda(s) = \sum_{n \in \Lambda \setminus \{0\}} \|n\|^{-s}$, the $m$-th small-$t$ expansion coefficient
--
--   $$c_m(d,\Lambda,\alpha) = \operatorname{vol}(\mathbb{T}^d)\,\frac{(-1)^m}{m!}\,2^{m\alpha}\pi^{-d/2}\,\frac{\Gamma((d+m\alpha)/2)}{\Gamma(-m\alpha/2)}\,\zeta_\Lambda(d + m\alpha),$$
--
--   **Mainardi's $M$-Wright function** $M_\beta(r) = \sum_{n=0}^\infty \frac{(-r)^n}{n!\,\Gamma(1 - \beta(n+1))}$ and its $K$-term Taylor remainder $R_{\beta,K}(r)$ at $r = 0$, and the $K$-subtracted Mittag–Leffler trace $\mathcal{Z}_{\Lambda,\alpha,\beta}^{(K)}(t)$ with $K = \lfloor d/\alpha \rfloor$.
--
--   These definitions allow uniform formulation of the tri-regime transition at $\alpha = 1$, Gevrey-$(\alpha - 1)$ resurgence bounds for $1 < \alpha < 2$, and Mainardi–Wright scale-split convergence for time-fractional diffusion.
--
--   **Formalization Note** Imports `Definitions.Def_FractionalCalc_mittagLeffler` for `FractionalCalc.mittagLeffler` ($E_{\beta,1}$). Under Mathlib's `Real.Gamma` convention ($\Gamma(x) = 0$ for $x \in \mathbb{Z}_{\le 0}$ and $a/0 = 0$), poles of $\Gamma$ in denominators yield $0$, matching the exact vanishing of $1/\Gamma$.
-- source:
--   Epstein 1903/1906 (doi:10.1007/BF01444309); Mainardi 2020 (arXiv:2003.12385)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Definitions.hex_0f.hex_c5.Def_FractionalCalc_mittagLeffler

set_option autoImplicit false

namespace FractionalTorusHeatTrace

/-- The Epstein zeta function `ζ_Λ(s) = ∑_{n ∈ Λ \ {0}} ‖n‖^(-s)` for `s > d`. -/
noncomputable def epsteinZeta {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (s : ℝ) : ℝ :=
  ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
    ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-s)

/-- The `m`-th coefficient (`m ≥ 1`) of `t^m` in the formal Epstein-zeta small-`t` expansion
of `Z_{Λ,α}(t) - Weyl_{Λ,α}(t)`:
`vol(T^d) * ((-1)^m / m!) * 2^(m α) * π^(-d/2) * (Γ((d + m α)/2) / Γ(-m α / 2)) * ζ_Λ(d + m α)`. -/
noncomputable def epsteinExpansionCoeff (d : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (α : ℝ) (m : ℕ) : ℝ :=
  torusCovolume Λ *
    (((-1 : ℝ) ^ m / (m.factorial : ℝ)) *
      ((2 : ℝ) ^ ((m : ℝ) * α) * Real.pi ^ (-(d : ℝ) / 2)) *
      (Real.Gamma (((d : ℝ) + (m : ℝ) * α) / 2) / Real.Gamma (-((m : ℝ) * α) / 2)) *
      epsteinZeta Λ ((d : ℝ) + (m : ℝ) * α))

/-- Mainardi's `M`-Wright auxiliary function
`M_β(r) = ∑_{n=0}^∞ (-r)^n / (n! Γ(1 - β(n + 1)))` for `β ∈ (0, 1)` and `r ≥ 0`. -/
noncomputable def mainardiWright (β r : ℝ) : ℝ :=
  ∑' n : ℕ, (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))

/-- The `K`-term Taylor remainder of Mainardi's `M`-Wright function at `r = 0`:
`M_β(r) - ∑_{n=0}^{K-1} (-r)^n / (n! Γ(1 - β(n + 1)))`. -/
noncomputable def mainardiWrightRemainder (β : ℝ) (K : ℕ) (r : ℝ) : ℝ :=
  mainardiWright β r -
    ∑ n ∈ Finset.range K,
      (-r) ^ n / ((n.factorial : ℝ) * Real.Gamma (1 - β * ((n : ℝ) + 1)))

/-- The `K`-subtracted Mittag-Leffler spectral summand at frequency norm `r = ‖k‖`:
`E_{β,1}(-t^β (2π r)^α) - ∑_{j=1}^K ((-1)^(j-1) / Γ(1 - β j)) * (t^β (2π r)^α)^(-j)`. -/
noncomputable def mittagLefflerSubtractedTerm
    (β α t : ℝ) (K : ℕ) (r : ℝ) : ℝ :=
  FractionalCalc.mittagLeffler β 1 (-(t ^ β * (2 * Real.pi * r) ^ α)) -
    ∑ j ∈ Finset.Icc 1 K,
      ((-1 : ℝ) ^ (j - 1) / Real.Gamma (1 - β * (j : ℝ))) *
        (t ^ β * (2 * Real.pi * r) ^ α) ^ (-(j : ℝ))

/-- The strictly trace-class `K`-subtracted Mittag-Leffler trace for `β ∈ (0, 1)`, `α ∈ (0, 2]`,
with `K = ⌊d / α⌋`, summed over `k ∈ Λ* \ {0}`. -/
noncomputable def mittagLefflerSubtractedTrace {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (α β t : ℝ) : ℝ :=
  ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
    mittagLefflerSubtractedTerm β α t (Nat.floor ((d : ℝ) / α))
      ‖(k : EuclideanSpace ℝ (Fin d))‖

end FractionalTorusHeatTrace


