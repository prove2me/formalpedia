-- Prove2me | Definitions.hex_9d.hex_d1.Def_ScreeningFrontiers_DemandProfile
-- name    : ScreeningFrontiers_DemandProfile
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:51.66333+00:00
-- url     : https://prove2.me/theorems/9dd1038e-d52d-5eba-9789-96ed85716655
-- title:
--   Differentiable strong frontiers and the demand-profile mechanism (§3.2)
-- statement:
--   A differentiable strong frontier is a strong frontier $\{\xi_s\}_{s\in[0,1]}$ in increasing surplus order with $\xi_0=\emptyset$ and $s\mapsto v(\xi_s,t)$ of class $C^1$. With $F^{-1}(1-q)$ the type at quantile $q$, $\Delta P(s,q)=\partial_s v(\xi_s,F^{-1}(1-q))$. A selection is a nonincreasing $q^\star:[0,1]\to[0,1]$ with $q^\star(s)\in\arg\max_{q\in[0,1]}\Delta P(s,q)q$. The demand-profile mechanism gives type $t$ the allocation $\xi_{\sigma(t)}$, $\sigma(t)=\sup\{s:q^\star(s)\ge1-F(t)\}$ ($0$ if none), at price $\int_0^{\sigma(t)}\Delta P(s,q^\star(s))ds$. The frontier is interior if every maximizer of $\Delta P(s,\cdot)q$ lies in $(0,1)$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 3.2, pp. 17–18

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders

open MeasureTheory Set

namespace ScreeningFrontiers

variable {X : Type*}

/-- A differentiable strong frontier (arXiv:2602.20087v2, Section 3.2, p. 17): a strong frontier
`X⋆ = {ξ s}_{s ∈ [0,1]}` indexed (after normalization) by `s ∈ [0,1]` in increasing surplus order,
starting at the outside option (`ξ 0 = o`), such that the demand curve `P(ξ s, q)` is continuously
differentiable in `s` for each `q`; in type space, `s ↦ v(ξ s, t)` is `C¹` on `[0,1]` for every
type `t`.

**Formalization Note.** The paper's upper bound `∫₀¹ max_q ∆P(s,q)·q ds` and the upgrade prices
price every unit of the frontier as an upgrade from `s = 0`, so the index starts at the outside
option (read: `ξ 0 = o`). -/
def IsDiffStrongFrontier [TopologicalSpace X] (v vt : X → ℝ → ℝ) (o : X) (tl th : ℝ)
    (ξ : ℝ → X) : Prop :=
  ξ 0 = o ∧ IsStrongFrontier v vt o tl th (ξ '' Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → surplusLT v tl th (ξ s) (ξ s')) ∧
    ∀ t ∈ Icc tl th, ContDiffOn ℝ 1 (fun s => v (ξ s) t) (Icc 0 1)

/-- The type at quantile `q`: `F⁻¹(1 − q)` (arXiv:2602.20087v2, p. 11). -/
noncomputable def quantileType (tl th : ℝ) (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  cdfInv tl th f (1 - q)

/-- The marginal demand curve for the upgrade at `s`:
`∆P(s,q) := ∂_s P(ξ s, q) = ∂_s v(ξ s, F⁻¹(1 − q))` (arXiv:2602.20087v2, p. 17). -/
noncomputable def marginalDemand (v : X → ℝ → ℝ) (tl th : ℝ) (f : ℝ → ℝ) (ξ : ℝ → X) (s q : ℝ) :
    ℝ :=
  derivWithin (fun r => v (ξ r) (quantileType tl th f q)) (Icc 0 1) s

/-- A demand-profile selection (arXiv:2602.20087v2, pp. 17–18): a nonincreasing map
`s ↦ q⋆(s) ∈ [0,1]` on `[0,1]` such that `q⋆(s)` maximizes the upgrade revenue `∆P(s,q)·q` over
`q ∈ [0,1]` for every `s ∈ [0,1]`. -/
def IsDPSelection (v : X → ℝ → ℝ) (tl th : ℝ) (f : ℝ → ℝ) (ξ : ℝ → X) (qs : ℝ → ℝ) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, qs s ∈ Icc (0 : ℝ) 1 ∧
      ∀ q ∈ Icc (0 : ℝ) 1, marginalDemand v tl th f ξ s q * q ≤
        marginalDemand v tl th f ξ s (qs s) * qs s) ∧
    AntitoneOn qs (Icc 0 1)

/-- The highest upgrade bought by type `t` under the profile of upgrade prices: the largest index
`s ∈ [0,1]` whose `q⋆(s)` is at least the type's quantile `1 − F(t)` (`0`, i.e. the outside option,
if there is none). -/
noncomputable def dpIndex (tl : ℝ) (f : ℝ → ℝ) (qs : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup {s ∈ Icc (0 : ℝ) 1 | 1 - densityCDF tl f t ≤ qs s}

/-- The demand-profile mechanism (arXiv:2602.20087v2, pp. 17–18; Wilson 1993): upgrade `s` is
priced at `∆P(s, q⋆(s))`; type `t` buys every upgrade up to `dpIndex t`, so it receives
`ξ (dpIndex t)` and pays `∫₀^{dpIndex t} ∆P(s, q⋆(s)) ds`. -/
noncomputable def dpMechanism (v : X → ℝ → ℝ) (tl th : ℝ) (f : ℝ → ℝ) (ξ : ℝ → X)
    (qs : ℝ → ℝ) : Mech X where
  alloc t := ξ (dpIndex tl f qs t)
  pay t := ∫ s in (0 : ℝ)..dpIndex tl f qs t, marginalDemand v tl th f ξ s (qs s)

/-- The frontier is interior (arXiv:2602.20087v2, p. 18): every monopoly quantity of every upgrade
pricing problem is interior, `argmax_{q ∈ [0,1]} ∆P(s,q)·q ⊆ (0,1)` for all `s ∈ [0,1]`. -/
def IsInteriorFrontier (v : X → ℝ → ℝ) (tl th : ℝ) (f : ℝ → ℝ) (ξ : ℝ → X) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
    (∀ q' ∈ Icc (0 : ℝ) 1, marginalDemand v tl th f ξ s q' * q' ≤ marginalDemand v tl th f ξ s q * q) →
      q ∈ Ioo (0 : ℝ) 1

end ScreeningFrontiers


