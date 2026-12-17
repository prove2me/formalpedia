-- Prove2me | Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
-- name    : CarbonPricingTraffic_CreditScheme
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:18.632976+00:00
-- url     : https://prove2.me/theorems/72da2699-d2bd-5dd4-b013-64e149229d24
-- title:
--   Tradable credit schemes and market equilibria
-- statement:
--   A tradable credit scheme $(B,g)$ issues $B\ge0$ credits and charges a constant $g_{i,p}\ge0$ per unit of flow on path $p$ of commodity $i$ (edge charges $g_e$ give $g_{i,p}=\sum_{e\in p}g_e$); $G(x)=\sum g_{i,p}x_{i,p}$. A pair $(x,\lambda)$ is a **market equilibrium** if $\lambda\ge0$, $x\in\mathrm{WE}(\lambda)$, $G(x)\le B$ and $\lambda\,(G(x)-B)=0$; $\lambda$ is then a **market equilibrium price**.
--
--   **Formalization Note** Per-path constant charges contain the paper's per-edge charges as the separable special case.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-!
# Tradable credit schemes and market equilibria

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2, Section 5.3 (pp. 33–34, PDF 33–34).

**Formalization Note.**
* A tradable credit scheme `(B, g)` has `B ≥ 0` credits and a charge per unit of flow; the paper
  charges per edge (`g_e ≥ 0`), so a path `p` of commodity `i` is charged `g_{i,p} = ∑_{e ∈ p} g_e`
  and `G(x) = ∑_e g_e x_e = ∑_{(i,p)} g_{i,p} x_{i,p}`. Here the scheme is stated with an
  arbitrary constant nonnegative charge `g0 (i,p)` per path (the edge charges are the special
  case); the single externality class is `Inst.single g0`.
* `(x, λ)` is a market equilibrium if `x ∈ WE(λ)` (which includes `x ∈ F`), `λ ≥ 0`,
  `G(x) ≤ B` and `λ (G(x) − B) = 0` (p. 34).
-/

namespace Inst

variable (N : Inst)

/-- A market equilibrium `(x, t)` of the tradable credit scheme `(B, g0)` (p. 34). -/
def IsMarketEquilibrium (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (B : ℝ) (x : N.Flow) (t : ℝ) :
    Prop :=
  0 ≤ t ∧ x ∈ N.WE1 τ g0 t ∧ N.G1 g0 x ≤ B ∧ t * (N.G1 g0 x - B) = 0

/-- `t` is a market equilibrium price of `(B, g0)`: some `x` makes `(x, t)` a market equilibrium. -/
def IsMarketEqPrice (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (B : ℝ) (t : ℝ) : Prop :=
  ∃ x, N.IsMarketEquilibrium τ g0 B x t

end Inst

end CarbonPricingTraffic


