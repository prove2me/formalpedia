-- Prove2me | Definitions.hex_19.hex_b0.Def_LPCA_BottleneckDistance_Defs
-- name    : LPCA_BottleneckDistance_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-13T21:37:47.328459+00:00
-- url     : https://prove2.me/theorems/19b072ba-1b01-57df-8a89-439209b01db1
-- title:
--   Bottleneck distance of finite interval barcodes
-- statement:
--   Bottleneck distance between finite lists of nonempty real intervals, used for barcodes of $\mathbb R^{\mathrm{op}}$-indexed persistence modules. A nonempty real interval is a nonempty order-convex subset $J\subseteq\mathbb R$; endpoint decorations are not recorded.
--
--   For finite lists $\mathcal J=(J_1,\dots,J_m)$ and $\mathcal K=(K_1,\dots,K_n)$ and $\delta\in\mathbb R$, a **$\delta$-matching** is a partial injection $\mu$ from the positions of $\mathcal J$ to the positions of $\mathcal K$ such that
--   $$d_H(J_a,K_{\mu(a)})\le\delta\ \text{ for matched }a,\qquad \operatorname{diam}(J_a)\le2\delta\ \text{ for unmatched }a,\qquad \operatorname{diam}(K_c)\le2\delta\ \text{ for }c\notin\operatorname{im}\mu,$$
--   where $d_H$ is the Hausdorff distance and $\operatorname{diam}$ the diameter, both valued in $[0,\infty]$. For intervals with endpoints $b\le d$ and $b'\le d'$ these are $\max(|b-b'|,|d-d'|)$ and $d-b$, the $\ell^\infty$ cost of matching the points $(b,d)$ and $(b',d')$ and twice the $\ell^\infty$ distance of $(b,d)$ to the diagonal. An unbounded interval has infinite diameter and must be matched to an interval unbounded on the same side.
--
--   The **bottleneck distance** is
--   $$d_b(\mathcal J,\mathcal K)=\inf\{\delta\ge0:\ \text{a }\delta\text{-matching of }\mathcal J\text{ and }\mathcal K\text{ exists}\}\in[0,\infty],$$
--   which is $\infty$ when no matching exists. It depends only on the multisets of intervals.
-- source:
--   https://arxiv.org/abs/2609.02858v1, §3.5 (bottleneck distance $d_b$ used in Theorem 3.16 and Theorem 3.18), following Chazal–de Silva–Glisse–Oudot.

import Definitions.hex_3c.hex_3a.Def_LPCA_Solutions_LPCA_IntervalContainmentTests_BarcodeUniqueness20261026_Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.EMetricSpace.Diam

set_option autoImplicit false

namespace LPCA

/-- A `δ`-matching between two finite lists of nonempty real intervals:
a partial injection from the first list to the second such that matched
intervals have Hausdorff distance at most `δ` (for real intervals this is the
larger of the differences of their lower and of their upper endpoints), and
every unmatched interval, in either list, has diameter at most `2 * δ`
(that is, it lies within `δ` of the diagonal). Endpoint decorations
(open or closed) do not affect these costs. -/
def IntervalListMatching (js ks : List NonemptyRealInterval) (δ : ℝ) : Prop :=
  ∃ m : Fin js.length → Option (Fin ks.length),
    (∀ (a b : Fin js.length) (c : Fin ks.length), m a = some c → m b = some c → a = b) ∧
    (∀ (a : Fin js.length) (c : Fin ks.length), m a = some c →
      Metric.hausdorffEDist (js.get a).1 (ks.get c).1 ≤ ENNReal.ofReal δ) ∧
    (∀ a : Fin js.length, m a = none →
      Metric.ediam (js.get a).1 ≤ ENNReal.ofReal (2 * δ)) ∧
    (∀ c : Fin ks.length, (∀ a : Fin js.length, m a ≠ some c) →
      Metric.ediam (ks.get c).1 ≤ ENNReal.ofReal (2 * δ))

/-- The bottleneck distance between two finite lists of nonempty real
intervals, valued in `[0, ∞]`: the infimum of the nonnegative `δ` admitting a
`δ`-matching (it is `∞` when no matching exists). -/
noncomputable def intervalListBottleneckDistance (js ks : List NonemptyRealInterval) :
    ENNReal :=
  ⨅ (δ : ℝ) (_ : 0 ≤ δ) (_ : IntervalListMatching js ks δ), ENNReal.ofReal δ

end LPCA


