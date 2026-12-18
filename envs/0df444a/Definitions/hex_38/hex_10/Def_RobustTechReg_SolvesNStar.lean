-- Prove2me | Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar
-- name    : RobustTechReg_SolvesNStar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:35.22711+00:00
-- url     : https://prove2.me/theorems/38105605-7295-5684-8d7b-6935ad19f059
-- title:
--   Nature's problem (N*), direct and extremal distributions, obedient bad news, $\hat f_{l_0}$
-- statement:
--   Appendix B.1 (pp. 73–75). For the agent's net indirect utility $U_\varphi$ and prior $\mu_0$, Nature's problem (N*) is $\inf_f\int V(\mu,l)f(d\mu,dl)$ over probability distributions $f$ on $[0,1]\times\mathcal L$ subject to [Martingale] $\int\mu\,df=\mu_0$; [OC-C] $\int_{l>s}U_\varphi(\mu,l)\,df\ge\int_{l>s}U_\varphi(\mu,s)\,df$ for all $s\in\mathcal L$; [OC-S] $\mu\le\mu^*_{U_\varphi}(l)$ for all $(\mu,l)\in\operatorname{supp}f$. $E$ is the set of $f$ with $\operatorname{supp}f\subseteq(\{0,\mu^*_{U_\varphi}(l)\}\times[0,L))\cup(\{0,1\}\times\{L\})$; $f$ is an **obedient bad news process** if $\operatorname{supp}f\subseteq(\{0\}\times[0,L])\cup\{(1,L)\}$. $\hat f_{l_0}$ is supported on $(\{0\}\times[l_0,L])\cup\{(1,L)\}$ with $\hat f_{l_0}(\{(1,L)\})=\mu^*_{U_\varphi}(l_0)$ and $\hat f_{l_0}(\{0\}\times[s,L])=\mu^*_{U_\varphi}(l_0)/\mu^*_{U_\varphi}(s)-\mu^*_{U_\varphi}(l_0)$.
--
--   **Formalization Note** The support is the set of points all of whose neighbourhoods have positive mass. The tail formula for $\hat f_{l_0}$ is imposed for $s<L$; the mass at $(0,L)$ is then the remainder.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix B.1, pp. 73–75

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- The support of a measure on `Δ(Θ) × L ⊆ ℝ × ℝ`: points all of whose neighbourhoods have
positive mass. -/
def msupp (f : Measure (ℝ × ℝ)) : Set (ℝ × ℝ) := {p | ∀ U ∈ 𝓝 p, 0 < f U}

/-- `f ∈ Δ(Δ(Θ) × L)`: a probability distribution over (belief, level) pairs carried by
`[0,1] × L`. -/
def IsBeliefLevelDist (L : TechSpace) (f : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure f ∧ f (Set.Icc (0 : ℝ) 1 ×ˢ L.carrier)ᶜ = 0

/-- The constraints of **Nature's problem (N*)** (Appendix B.1, p. 73) for the agent's indirect
utility `Uφ` and prior `µ₀`:
[Martingale] `∫ µ df = µ₀`;
[OC-C] `∫_{l>s} Uφ(µ,l) df ≥ ∫_{l>s} Uφ(µ,s) df` for all `s ∈ L`;
[OC-S] `µ ≤ µ*_{Uφ}(l)` for all `(µ,l) ∈ supp f`. -/
def NStarFeasible (L : TechSpace) (μ₀ : ℝ) (Uφ : StatePayoff) (f : Measure (ℝ × ℝ)) : Prop :=
  IsBeliefLevelDist L f ∧ ∫ p, p.1 ∂f = μ₀ ∧
    (∀ s ∈ L.carrier, ∫ p in {p : ℝ × ℝ | s < p.2}, Uφ.ind p.1 s ∂f ≤
      ∫ p in {p : ℝ × ℝ | s < p.2}, Uφ.ind p.1 p.2 ∂f) ∧
    ∀ p ∈ msupp f, p.1 ≤ beliefThreshold Uφ L p.2

/-- `f` **solves (N*)**: it is feasible and minimizes `∫ V(µ,l) df` among feasible distributions
(Appendix B.1, p. 73). -/
def SolvesNStar (L : TechSpace) (μ₀ : ℝ) (v Uφ : StatePayoff) (f : Measure (ℝ × ℝ)) : Prop :=
  NStarFeasible L μ₀ Uφ f ∧
    ∀ f', NStarFeasible L μ₀ Uφ f' → ∫ p, v.ind p.1 p.2 ∂f ≤ ∫ p, v.ind p.1 p.2 ∂f'

/-- The set `E` of **direct and extremal** distributions (Appendix B.1, p. 74):
`supp f ⊆ ({0, µ*_{Uφ}(l)} × [0, L)) ∪ ({0, 1} × {L})`. -/
def IsDirectExtremal (L : TechSpace) (Uφ : StatePayoff) (f : Measure (ℝ × ℝ)) : Prop :=
  ∀ p ∈ msupp f, (p.2 < L.top ∧ (p.1 = 0 ∨ p.1 = beliefThreshold Uφ L p.2)) ∨
    (p.2 = L.top ∧ (p.1 = 0 ∨ p.1 = 1))

/-- An **obedient bad news process** (Appendix B.1, p. 74): `supp f ⊆ ({0} × [0, L]) ∪ ({1} × {L})`. -/
def IsObedientBadNews (L : TechSpace) (f : Measure (ℝ × ℝ)) : Prop :=
  ∀ p ∈ msupp f, (p.1 = 0 ∧ p.2 ∈ Set.Icc 0 L.top) ∨ (p.1 = 1 ∧ p.2 = L.top)

/-- The distribution `f̂_{l₀}` (Appendix B.1, p. 75): supported on `({0} × [l₀, L]) ∪ {(1, L)}` with
`f̂_{l₀}({(1, L)}) = µ*_{Uφ}(l₀)` and `f̂_{l₀}({0} × [s, L]) = µ*_{Uφ}(l₀)/µ*_{Uφ}(s) − µ*_{Uφ}(l₀)`
for every level `s ∈ [l₀, L)`.

**Formalization Note** These conditions determine `f̂_{l₀}` (the mass of `(0, L)` is the remainder);
the tail formula is imposed for `s < L` only, where it does not involve the convention
`µ*_{Uφ}(L) = 1`. -/
def IsFhat (L : TechSpace) (Uφ : StatePayoff) (l₀ : ℝ) (f : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure f ∧
    (∀ p ∈ msupp f, (p.1 = 0 ∧ p.2 ∈ Set.Icc l₀ L.top) ∨ p = (1, L.top)) ∧
    f {((1 : ℝ), L.top)} = ENNReal.ofReal (beliefThreshold Uφ L l₀) ∧
    ∀ s ∈ L.carrier, l₀ ≤ s → s < L.top →
      f ({(0 : ℝ)} ×ˢ Set.Icc s L.top) =
        ENNReal.ofReal (beliefThreshold Uφ L l₀ / beliefThreshold Uφ L s - beliefThreshold Uφ L l₀)

end RobustTechReg


