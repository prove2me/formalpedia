-- Prove2me | Definitions.hex_10.hex_2a.Def_ScreeningTollsDamages_TollCostModel
-- name    : ScreeningTollsDamages_TollCostModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:59.999696+00:00
-- url     : https://prove2.me/theorems/102a7409-a42f-53c7-b93d-1397408ee670
-- title:
--   Heterogeneous toll costs: the transformed model $(G, g, \lambda)$ and the weighted anti-hazard ratios
-- statement:
--   Types $(a,b,r)$ with unit toll cost $r \in [\underline r, \bar r]$, $\underline r > 0$, have a distribution $\tilde F$ with full support on $[0,1]^2 \times [\underline r, \bar r]$. The transformed values $(\hat a, \hat b) = (a/r, b/r)$ have distribution $G$ with density $g$ on $[0, 1/\underline r]^2$, and $\lambda(\hat a, \hat b) = E[r \mid a/r = \hat a, b/r = \hat b]$ (a version of the conditional expectation: $\int_{(a/r,b/r) \in S} r\,d\tilde F = \int_S \lambda\,dG$ for measurable $S$). The weighted inverse anti-hazard ratios are $\int_0^{\hat a} \lambda(\hat v, \hat b) g(\hat v, \hat b)\,d\hat v / g(\hat a, \hat b)$ and $\int_0^{\hat b} \lambda(\hat a, \hat v) g(\hat a, \hat v)\,d\hat v / g(\hat a, \hat b)$.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Section 7, pp. 27-28

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1

open MeasureTheory

namespace ScreeningTollsDamages

/-- The box `[0, 1]² × [r̲, r̄]` of types `(a, b, r)` with unit toll cost `r`
(arXiv:2508.04456v6, Section 7, p. 27). -/
def costBox (rlo rhi : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc rlo rhi

/-- The transformation `(a, b, r) ↦ (â, b̂) = (a/r, b/r)` to unit toll cost (p. 27). -/
noncomputable def costTransform (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / p.2.2, p.2.1 / p.2.2)

/-- The **heterogeneous toll-cost model** and its transformation (Section 7, pp. 27-28):
* `r̲ > 0`, `r̲ ≤ r̄`, and the type distribution `F̃` of `(a, b, r)` is a probability measure
  concentrated on `[0, 1]² × [r̲, r̄]` with full support there;
* the distribution `G` of the transformed values `(â, b̂) = (a/r, b/r)` (the image of `F̃`) has
  density `g` on `[0, 1/r̲]²`;
* `λ(â, b̂) = E[r | a/r = â, b/r = b̂]` is the welfare weight: a version of the conditional
  expectation of `r` given the transformed values, i.e. `∫_{(a/r, b/r) ∈ S} r dF̃ = ∫_S λ dG`
  for every measurable `S`. -/
def TollCostModel (Ftil : Measure (ℝ × ℝ × ℝ)) (rlo rhi : ℝ) (g lam : ℝ → ℝ → ℝ) : Prop :=
  0 < rlo ∧ rlo ≤ rhi ∧ IsProbabilityMeasure Ftil ∧ Ftil (costBox rlo rhi)ᶜ = 0 ∧
    (∀ U : Set (ℝ × ℝ × ℝ), IsOpen U → (U ∩ costBox rlo rhi).Nonempty → 0 < Ftil U) ∧
    Ftil.map costTransform = densityMeasure (1 / rlo) g ∧
    ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      ∫ p in costTransform ⁻¹' S, p.2.2 ∂Ftil = ∫ q in S, lam q.1 q.2 ∂(densityMeasure (1 / rlo) g)

/-- The weighted inverse anti-hazard ratio `∫_0^â λ(v̂, b̂) g(v̂, b̂) dv̂ / g(â, b̂)`
(Corollary 2, p. 28). -/
noncomputable def wAntiHazardA (g lam : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..a, lam v b * g v b) / g a b

/-- The weighted inverse anti-hazard ratio `∫_0^b̂ λ(â, v̂) g(â, v̂) dv̂ / g(â, b̂)`
(Corollary 2, p. 28). -/
noncomputable def wAntiHazardB (g lam : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ v in (0 : ℝ)..b, lam a v * g a v) / g a b

end ScreeningTollsDamages


