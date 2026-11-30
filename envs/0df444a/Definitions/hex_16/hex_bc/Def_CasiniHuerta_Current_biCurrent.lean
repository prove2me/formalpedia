-- Prove2me | Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
-- name    : CasiniHuerta_Current_biCurrent
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:31:18.144348+00:00
-- url     : https://prove2.me/theorems/16bc18d1-5d47-4028-91fd-8d53f62c4739
-- title:
--   The Poincaré-invariant bi-current $J^{\mu\nu}$ of Eq. (15), its conservation (14) and light-cone positivity (17)
-- statement:
--   Let $D\ge2$ and $F, G : (0,\infty)\to\mathbb R$. For a space-like separation $s = x - y$ with $l = \sqrt{s\cdot s}$, the **bi-current** of Eq. (15) is
--   $$J^{\mu\nu}(s) = \frac{s^\mu s^\nu}{(s\cdot s)^D}\,G(l) - \frac{g^{\mu\nu}}{(s\cdot s)^{D-1}}\,F(l),$$
--   where $(x-y)^{2D}$ in the paper means $((x-y)^2)^D = l^{2D}$.
--
--   1. $\partial_\mu = \partial/\partial s^\mu$ and $\partial^\mu = g^{\mu\alpha}\partial_\alpha$.
--   2. $J$ is **conserved**, Eq. (14), if $\sum_\mu \partial_\mu J^{\mu\nu}(s) = 0$ for every space-like $s$ and every $\nu$.
--   3. $J$ is **positive on the light cone** at $s$, Eq. (17), if $\sum_{\mu,\nu}\eta_{1\mu}J^{\mu\nu}(s)\eta_{2\nu}\ge0$ for all $\eta_1,\eta_2$ in the closed future light cone; it is positive on the light cone if this holds at every space-like $s$.
--
--   In the paper the mutual information of an extensive theory is the flux (13) of this bi-current through the two regions; (14) expresses independence of the Cauchy surfaces and (17) positivity and monotonicity of the mutual information.
--
--   **Formalization Note** Partial derivatives are Fréchet derivatives along coordinate vectors; when $F, G$ are differentiable on $(0,\infty)$, $J$ is differentiable on the open set of space-like $s$. At non-space-like $s$ the formula takes a value no statement uses.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 4 (PDF 4), Eqs. (13)–(15); p. 5 (PDF 5), Eq. (17)

import Mathlib
import Definitions.hex_f5.hex_1c.Def_CasiniHuerta_Current_Minkowski

namespace CasiniHuerta.Current

/-- The Poincaré-invariant bi-current, arXiv:0812.1773v2, Eq. (15), p. 4 (PDF 4), as a function of
the separation `s = x - y`:
`J^{μν}(s) = s^μ s^ν G(l) / (s·s)^D - g^{μν} F(l) / (s·s)^{D-1}`, `l = √(s·s)`.

Formalization Note: the paper's `(x - y)^{2D}` is `((x - y)²)^D = (s·s)^D = l^{2D}`; indices are
upper (contravariant). The formula is meant for space-like `s` (`s·s > 0`); at other `s` it is a
junk value that no statement uses. -/
noncomputable def biCurrent (D : ℕ) (F G : ℝ → ℝ) (s : Fin D → ℝ) (μ ν : Fin D) : ℝ :=
  s μ * s ν / (minkowski s s) ^ D * G (lorentzLength s)
    - metric μ ν / (minkowski s s) ^ (D - 1) * F (lorentzLength s)

/-- Partial derivative `∂_μ f(s) = ∂f/∂s^μ` of a function on `ℝ^D` (Fréchet derivative applied to
the `μ`-th basis vector). -/
noncomputable def partialDeriv {D : ℕ} (f : (Fin D → ℝ) → ℝ) (μ : Fin D) (s : Fin D → ℝ) : ℝ :=
  fderiv ℝ f s (Pi.single μ 1)

/-- Raised-index derivative `∂^μ f = g^{μα} ∂_α f`. -/
noncomputable def partialUp {D : ℕ} (f : (Fin D → ℝ) → ℝ) (μ : Fin D) (s : Fin D → ℝ) : ℝ :=
  metricSign μ * partialDeriv f μ s

/-- Conservation of the bi-current, arXiv:0812.1773v2, Eq. (14), p. 4: `∂_μ J^{μν}(s) = 0`
(sum over `μ`, no metric) at every space-like separation `s` and for every `ν`. -/
def IsConserved (D : ℕ) (F G : ℝ → ℝ) : Prop :=
  ∀ s : Fin D → ℝ, IsSpacelike s → ∀ ν : Fin D,
    ∑ μ, partialDeriv (fun s' => biCurrent D F G s' μ ν) μ s = 0

/-- Light-cone positivity at a separation `s`, arXiv:0812.1773v2, Eq. (17), p. 5:
`η₁_μ J^{μν}(s) η₂_ν ≥ 0` for all `η₁, η₂` in the closed future light cone (lowered indices
`η_μ = g_{μα} η^α`). -/
def IsLightConePositiveAt (D : ℕ) [NeZero D] (F G : ℝ → ℝ) (s : Fin D → ℝ) : Prop :=
  ∀ η₁ ∈ futureLightCone D, ∀ η₂ ∈ futureLightCone D,
    0 ≤ ∑ μ, ∑ ν, lower η₁ μ * biCurrent D F G s μ ν * lower η₂ ν

/-- Light-cone positivity (17) at every space-like separation. -/
def IsLightConePositive (D : ℕ) [NeZero D] (F G : ℝ → ℝ) : Prop :=
  ∀ s : Fin D → ℝ, IsSpacelike s → IsLightConePositiveAt D F G s

end CasiniHuerta.Current


