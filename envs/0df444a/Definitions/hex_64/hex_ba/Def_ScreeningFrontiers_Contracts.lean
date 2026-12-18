-- Prove2me | Definitions.hex_64.hex_ba.Def_ScreeningFrontiers_Contracts
-- name    : ScreeningFrontiers_Contracts
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:08.01513+00:00
-- url     : https://prove2.me/theorems/64ba1f93-d0e3-550f-9a2b-75df31ffaf80
-- title:
--   Screening with contracts: $L^1(G)$ allocations and linear valuations (§3.3)
-- statement:
--   Allocations are bounded measurable $x:[0,1]\to[0,1]$, identified $G$-a.e., with the $L^1(G)$ norm and its Borel $\sigma$-algebra; $v(x,t)=\int x(s)u(s,t)\,dG(s)$. Menus $\{1_{[0,k]}\}_{k\in[0,1]}$ and $\{1_{[k,1]}\}_{k\in[0,1]}$. Setting: $G$ a probability on $[0,1]$, absolutely continuous, full support; $u$ positive, bounded, measurable, $C^1$ in $t$ with $u_t$ uniformly bounded.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 3.3, p. 20

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

/-- The contract space of Section 3.3 (arXiv:2602.20087v2, p. 20): functions `[0,1] → ℝ`, identified
`G`-almost everywhere and endowed with the `L¹(G)` norm, with the Borel σ-algebra of that norm.
The allocations are the elements with values in `[0,1]` (`contractAllocations`).

**Formalization Note.** Two functions equal `G`-a.e. have the same value for every type, so the
identification changes no allocation's value. -/
def ContractSpace (G : Measure ℝ) : Type := Lp ℝ 1 G

noncomputable instance (G : Measure ℝ) : MeasurableSpace (ContractSpace G) :=
  borel (Lp ℝ 1 G)

/-- The underlying function of a contract. -/
noncomputable def ContractSpace.toFun {G : Measure ℝ} (x : ContractSpace G) : ℝ → ℝ :=
  ((show Lp ℝ 1 G from x) : ℝ → ℝ)

/-- The allocations: bounded measurable functions `[0,1] → [0,1]`, i.e. contracts with values in
`[0,1]` `G`-a.e. -/
def contractAllocations (G : Measure ℝ) : Set (ContractSpace G) :=
  {x | ∀ᵐ s ∂G, x.toFun s ∈ Icc (0 : ℝ) 1}

/-- The linear valuation `v(x,t) := ∫ x(s) u(s,t) dG(s)` (arXiv:2602.20087v2, p. 20). -/
noncomputable def contractValue (G : Measure ℝ) (u : ℝ → ℝ → ℝ) (x : ContractSpace G) (t : ℝ) :
    ℝ :=
  ∫ s, x.toFun s * u s t ∂G

/-- The menu `{1_{[0,k]}}_{k ∈ [0,1]}`. -/
def lowerIndicatorMenu (G : Measure ℝ) : Set (ContractSpace G) :=
  {x | ∃ k ∈ Icc (0 : ℝ) 1, x.toFun =ᵐ[G] (Icc 0 k).indicator (fun _ => (1 : ℝ))}

/-- The menu `{1_{[k,1]}}_{k ∈ [0,1]}`. -/
def upperIndicatorMenu (G : Measure ℝ) : Set (ContractSpace G) :=
  {x | ∃ k ∈ Icc (0 : ℝ) 1, x.toFun =ᵐ[G] (Icc k 1).indicator (fun _ => (1 : ℝ))}

/-- The standing assumptions of the contract setting (arXiv:2602.20087v2, p. 20) on the measure
`G` on `[0,1]` and the kernel `u`: `G` is a probability measure on `[0,1]`, absolutely continuous,
with full support (every nonempty open subinterval of `[0,1]` has positive mass); `u` is positive,
bounded and measurable on `[0,1] × [t̲, t̄]`, and continuously differentiable in `t` with a
uniformly bounded derivative `u_t`. -/
def IsContractSetting (tl th : ℝ) (G : Measure ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  tl < th ∧ IsProbabilityMeasure G ∧ G (Icc 0 1)ᶜ = 0 ∧ G ≪ volume ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < G (Ioo a b)) ∧
    Measurable (fun z : ℝ × ℝ => u z.1 z.2) ∧
    (∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc tl th, 0 < u s t ∧ u s t ≤ C) ∧
    ∃ ut : ℝ → ℝ → ℝ, (∃ C', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc tl th, |ut s t| ≤ C') ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (ut s) (Icc tl th) ∧
        ∀ t ∈ Icc tl th, HasDerivWithinAt (u s) (ut s t) (Icc tl th) t

end ScreeningFrontiers


