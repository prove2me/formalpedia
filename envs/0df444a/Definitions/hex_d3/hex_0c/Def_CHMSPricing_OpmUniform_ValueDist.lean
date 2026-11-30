-- Prove2me | Definitions.hex_d3.hex_0c.Def_CHMSPricing_OpmUniform_ValueDist
-- name    : CHMSPricing_OpmUniform_ValueDist
-- status  : Definition
-- author  : @mikedeng1
-- created : 2026-10-04T11:14:52.374112+00:00
-- url     : https://prove2.me/theorems/d30c957c-2439-409e-b1bd-741bff51bbff
-- title:
--   Value distributions with a density, virtual valuations, regularity, and the product prior
-- statement:
--   Each agent's value for service is a real random variable with distribution function $F$ and density $f$. A **value distribution** is given by a bounded support $[\underline{v}, \overline{v}]$ with $0 \le \underline{v} < \overline{v}$ and a measurable density $f$ that is strictly positive on $[\underline{v}, \overline{v}]$ and integrates to $1$ there; the law of the value is the measure with density $f$ on $[\underline{v}, \overline{v}]$ and no mass outside it. Its distribution function is $F(x) = \Pr[v \le x]$.
--
--   Following Definition 1, the **virtual valuation** at value $x$ is
--   $$\phi(x) = x - \frac{1 - F(x)}{f(x)},$$
--   and following Definition 2, the distribution is **regular** if $\phi$ is monotone non-decreasing.
--
--   For agents indexed by a finite set $\iota$ with value distributions $(F_i)_{i \in \iota}$, the **type space** is the box $\prod_i [\underline{v}_i, \overline{v}_i]$ of value profiles, and the **prior** is the product of the laws: the values $v_i \sim F_i$ are drawn independently.
--
--   These are the primitives of the Bayesian single-parameter mechanism design problem (BSMD) of §2.1 on which every revenue statement of the mission is built.
--
--   **Formalization Note** The paper says only "distribution function $F_i$ with density $f_i$". The bounded support with a strictly positive density is a pinned convention (it makes $F$ continuous and strictly increasing on the support, so there are no atoms). Regularity is required on the support $[\underline{v}, \overline{v}]$, where $\phi$ is meaningful; the support may differ from agent to agent.
-- source:
--   Chawla, Hartline, Malec and Sivan, Multi-parameter Mechanism Design and Sequential Posted Pricing, arXiv:0907.2435v2, p. 4, §2.1; p. 12, Definitions 1–2

import Mathlib

namespace CHMSPricing.OpmUniform

open MeasureTheory

/-- A value distribution with density `f`, measurable and strictly positive on the bounded
interval `[lo, hi]` (`0 ≤ lo < hi`), integrating to `1` there and putting no mass outside
(standing pin P1 for "distribution function `Fᵢ` with density `fᵢ`", §2.1, p. 4). -/
structure ValueDist where
  lo : ℝ
  hi : ℝ
  f : ℝ → ℝ
  lo_nonneg : 0 ≤ lo
  lo_lt_hi : lo < hi
  f_measurable : Measurable f
  f_pos : ∀ x ∈ Set.Icc lo hi, 0 < f x
  f_intervalIntegrable : IntervalIntegrable f volume lo hi
  f_integral : ∫ x in lo..hi, f x = 1

namespace ValueDist

/-- The law of the value: density `f` on `[lo, hi]`, no mass outside. -/
noncomputable def law (D : ValueDist) : Measure ℝ :=
  (volume.restrict (Set.Icc D.lo D.hi)).withDensity (fun x => ENNReal.ofReal (D.f x))

/-- The distribution function `F(x) = Pr[v ≤ x]`. -/
noncomputable def cdf (D : ValueDist) (x : ℝ) : ℝ := (D.law (Set.Iic x)).toReal

/-- Definition 1 (p. 12): the virtual valuation `φ(v) = v − (1 − F(v)) / f(v)`. -/
noncomputable def virtualValue (D : ValueDist) (x : ℝ) : ℝ := x - (1 - D.cdf x) / D.f x

/-- Definition 2 (p. 12): `F` is regular if `φ` is monotone non-decreasing (on the support). -/
def Regular (D : ValueDist) : Prop := MonotoneOn D.virtualValue (Set.Icc D.lo D.hi)

end ValueDist

/-- The type space `∏ᵢ [loᵢ, hiᵢ]` of value profiles. -/
def typeSpace {ι : Type*} (D : ι → ValueDist) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => Set.Icc (D i).lo (D i).hi)

/-- The common prior: the values `vᵢ ∼ Fᵢ` are drawn independently (product measure). -/
noncomputable def prior {ι : Type*} [Fintype ι] (D : ι → ValueDist) : Measure (ι → ℝ) :=
  Measure.pi (fun i => (D i).law)

end CHMSPricing.OpmUniform


