-- Prove2me | Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
-- name    : ScreeningFrontiers_GeneralizedFrontier
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:51.368589+00:00
-- url     : https://prove2.me/theorems/0181ff2e-241f-54ad-967d-eb93d747f7d5
-- title:
--   Stochastic dominance, covering and generalized frontiers (§3.3)
-- statement:
--   For an order $r$ on $Y$, $a\preceq_{st}b$ iff $E_a h\le E_b h$ for every bounded measurable $h$ that is monotone on $(Y,r)$. The lottery $a$ weakly single-crosses $x$ from below at type $t$ if $v(a,s)\le v(x,s)$ for types $s\ge t$ and $v(a,s)\ge v(x,s)$ for $s\le t$ (the type-space form of single crossing of demand curves at quantile $1-F(t)$). $x$ is covered by $A$ if this holds at every type for some $a\in A$. A compact $X^\star$ is a **generalized frontier** if there are a total order $r$ on $X^\star$ and a compact (weak topology) set $A\subseteq\Delta(X^\star)$ totally ordered by $\preceq_{st}$ such that (i) every allocation is covered by $A$ and (ii) $v(y,t)-v(x,t)$ is strictly increasing in $t$ whenever $x\prec y$ in $X^\star$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 3.3, p. 18, footnote 18

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set

namespace ScreeningFrontiers

variable {X : Type*}

/-- `r` is a total order on `Y` (reflexive, antisymmetric, transitive and total on `Y`). -/
def IsTotalOn (r : X → X → Prop) (Y : Set X) : Prop :=
  (∀ x ∈ Y, r x x) ∧ (∀ x ∈ Y, ∀ y ∈ Y, r x y → r y x → x = y) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, r x y → r y z → r x z) ∧ (∀ x ∈ Y, ∀ y ∈ Y, r x y ∨ r y x)

/-- The stochastic dominance order `a ⪯st b` induced by an order `r` on `Y`
(arXiv:2602.20087v2, Section 3.3, p. 18): `E_a[h] ≤ E_b[h]` for every monotone function `h` on
`(Y, r)`.

**Formalization Note.** The test functions are the bounded measurable functions on `X` whose
restriction to `Y` is monotone along `r` (so that both expectations exist); the lotteries compared
are concentrated on `Y`. -/
def stLE [MeasurableSpace X] (r : X → X → Prop) (Y : Set X) (a b : Measure X) : Prop :=
  ∀ h : X → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
    (∀ x ∈ Y, ∀ y ∈ Y, r x y → h x ≤ h y) → ∫ x, h x ∂a ≤ ∫ x, h x ∂b

/-- The demand curve `P(a,·)` of the lottery `a` weakly single-crosses `P(x,·)` from below at the
quantile of type `t` (arXiv:2602.20087v2, p. 18 and footnote 18), in type space: `v(a,s) ≤ v(x,s)`
for all types `s ≥ t` and `v(a,s) ≥ v(x,s)` for all types `s ≤ t` (in `[t̲, t̄]`).

**Formalization Note.** Quantile `q = 1 − F(t)` is decreasing in `t`, so "at or below quantile
`q`" means "at or above type `t`"; the type-space form does not depend on `F`. -/
def SingleCrossesBelowAt [MeasurableSpace X] (v : X → ℝ → ℝ) (tl th : ℝ) (a : Measure X) (x : X)
    (t : ℝ) : Prop :=
  ∀ s ∈ Icc tl th, (t ≤ s → lotteryValue v a s ≤ v x s) ∧ (s ≤ t → v x s ≤ lotteryValue v a s)

/-- `x` is covered by the set of lotteries `A` (arXiv:2602.20087v2, p. 18): for every quantile
`q ∈ [0,1]` (every type `t ∈ [t̲, t̄]`) some `a ∈ A` has a demand curve that weakly single-crosses
that of `x` from below at `q`. -/
def CoveredBy [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (v : X → ℝ → ℝ) (tl th : ℝ) (x : X) (A : Set (ProbabilityMeasure X)) : Prop :=
  ∀ t ∈ Icc tl th, ∃ a ∈ A, SingleCrossesBelowAt v tl th (a : Measure X) x t

/-- `Xs` is a generalized frontier witnessed by the total order `r` on `Xs` and the set of
lotteries `A` (arXiv:2602.20087v2, Section 3.3, p. 18): `Xs` is compact, `A ⊆ ∆(Xs)` is compact (in
the topology of weak convergence) and totally ordered by `⪯st`, (i) every allocation `x ∈ X` is
covered by `A`, and (ii) `P(y,q) − P(x,q)` is strictly decreasing in `q` (i.e. `v(y,t) − v(x,t)` is
strictly increasing in `t ∈ [t̲, t̄]`) for all `x ≺ y` in `Xs`. -/
def IsGeneralizedFrontierWith [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (v : X → ℝ → ℝ) (tl th : ℝ) (Xs : Set X) (r : X → X → Prop)
    (A : Set (ProbabilityMeasure X)) : Prop :=
  IsCompact Xs ∧ IsTotalOn r Xs ∧ IsCompact A ∧ (∀ a ∈ A, (a : Measure X) Xsᶜ = 0) ∧
    (∀ a ∈ A, ∀ b ∈ A, stLE r Xs (a : Measure X) b ∨ stLE r Xs (b : Measure X) a) ∧
    (∀ x : X, CoveredBy v tl th x A) ∧
    (∀ x ∈ Xs, ∀ y ∈ Xs, r x y → x ≠ y → StrictMonoOn (fun t => v y t - v x t) (Icc tl th))

/-- A generalized frontier (arXiv:2602.20087v2, p. 18): some total order on `Xs` and some set of
lotteries witness `IsGeneralizedFrontierWith`. The notion does not depend on the type distribution
or on the welfare weights. -/
def IsGeneralizedFrontier [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (v : X → ℝ → ℝ) (tl th : ℝ) (Xs : Set X) : Prop :=
  ∃ (r : X → X → Prop) (A : Set (ProbabilityMeasure X)), IsGeneralizedFrontierWith v tl th Xs r A

end ScreeningFrontiers


