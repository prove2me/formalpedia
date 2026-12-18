-- Prove2me | Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
-- name    : KIIDEdgeMatch_Core_Arrivals
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:15.70448+00:00
-- url     : https://prove2.me/theorems/d0e39b7a-0c7a-55cd-a228-763314e42bfd
-- title:
--   KIID arrivals: expectations, the realized graph, $\mathrm{OPT}$ and $\mathbb E[\mathrm{OPT}]$
-- statement:
--   In the KIID edge-arrival model each of the online edges samples its type uniformly at random from $E$, independently. An arrival sequence $\omega = (e_1,\dots,e_k)$ is therefore uniform on $E^k$, and the **expectation** of a quantity $X(\omega)$ over $k$ arrivals is the finite average $|E|^{-k}\sum_{\omega\in E^k} X(\omega)$; the **probability** of an event is the expectation of its indicator.
--
--   $\mathrm{OPT}(\omega)$ is the size of a maximum matching of the **realized graph**: the largest set of pairwise vertex-disjoint edge types each of which arrived at least once in $\omega$ (a type that arrives several times can be used once). $\mathbb E[\mathrm{OPT}]$ averages $\mathrm{OPT}$ over the $m = |E|$ arrivals.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, §2, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_21.hex_2e.Def_KIIDEdgeMatch_Core_TypeGraph

namespace KIIDEdgeMatch

open Classical

noncomputable section

/-- **Expectation over `k` KIID arrivals** (arXiv:2606.16537v1, §2, p. 7, PDF 8): each online edge
samples its type uniformly and independently from `E`, so an arrival sequence `ω = (e_1, …, e_k)` is
uniform on `E^k = (Fin k → E)` and the expectation of `X` is the finite average
`|E|^{-k} · Σ_{ω ∈ E^k} X(ω)`. -/
def expect {E : Type*} [Fintype E] (k : ℕ) (X : (Fin k → E) → ℝ) : ℝ :=
  (∑ ω : Fin k → E, X ω) / (Fintype.card E : ℝ) ^ k

/-- The **probability** of an event on `k` KIID arrivals: the expectation of its indicator. -/
def prob {E : Type*} [Fintype E] (k : ℕ) (P : (Fin k → E) → Prop) : ℝ :=
  expect k fun ω => if P ω then 1 else 0

namespace TypeGraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- `OPT(ω)`, the size of a maximum matching of the **realized graph** of the arrival sequence `ω`
(p. 7): the largest set of pairwise vertex-disjoint edge types each of which arrived at least once.
A type that arrives several times can be used once. -/
def opt {k : ℕ} (ω : Fin k → E) : ℕ :=
  (((Finset.univ.image ω).powerset).filter
    (EdmondsMatching65.Polyhedron.IsMatching G.toGraph)).sup Finset.card

/-- `E[OPT]`: the expected size of a maximum matching of the realized graph after the `m = |E|`
online edges have arrived (p. 7). -/
def expOpt : ℝ := expect G.m fun ω => (G.opt ω : ℝ)

end TypeGraph

end

end KIIDEdgeMatch


