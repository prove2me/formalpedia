-- Prove2me | Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery
-- name    : ScreeningFrontiers_AdjLottery
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T01:49:58.420127+00:00
-- url     : https://prove2.me/theorems/3027fbd5-7430-5839-85aa-029460db7865
-- title:
--   Adjacent two-point lotteries on a chain
-- statement:
--   Three auxiliary notions for the reconstruction step of the proofs of Theorems 1–3.
--
--   1. **Two-point lottery.** For allocations $y, y'$ and $\alpha \in [0,1]$, $\mathrm{pairLottery}(y,y',\alpha) := (1-\alpha)\,\delta_y + \alpha\,\delta_{y'}$ is the lottery that gives $y'$ with probability $\alpha$ and $y$ with probability $1-\alpha$.
--
--   2. **Adjacency.** For a relation $\preceq$ (written $r$) and a set $Y$, two elements $y, y' \in Y$ are *adjacent* if $y \preceq y'$ and every $z \in Y$ with $y \preceq z \preceq y'$ equals $y$ or $y'$. Taking $y = y'$ is allowed, so Dirac lotteries are included.
--
--   3. **Adjacent lotteries.** $\mathrm{adjLotteries}(r, Y)$ is the set of two-point lotteries $(1-\alpha)\delta_y + \alpha\delta_{y'}$ with $y, y'$ adjacent in $(Y, r)$ and $\alpha \in [0,1]$.
--
--   In the paper, for a finite frontier $X^\star = \{\varnothing, x_1, \dots, x_m\}$ ordered by surplus, this is the set
--   $$A := \{ a \in \Delta(X^\star) : a \in \Delta(\{x_{j-1}, x_j\}) \text{ for some } x_j \in X^\star \},$$
--   the set of reconstruction lotteries, which is totally ordered by first-order stochastic dominance. The definition here applies to arbitrary (also infinite) chains.
--
--   **Formalization Note.** Probabilities are encoded with `ENNReal.ofReal`, so for $\alpha \in [0,1]$ the measure is a probability measure.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 4.1, p. 23 (reconstruction lottery) and p. 24 (the set A of lotteries on adjacent frontier elements)

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms

open MeasureTheory Set

namespace ScreeningFrontiers

variable {X : Type*}

/-- The two-point lottery that gives `y'` with probability `α` and `y` with probability `1 − α`
(arXiv:2602.20087v2, Section 4.1, p. 23: the reconstruction lottery over `{x₋(t), x₊(t)}`). -/
noncomputable def pairLottery [MeasurableSpace X] (y y' : X) (α : ℝ) : Measure X :=
  ENNReal.ofReal (1 - α) • Measure.dirac y + ENNReal.ofReal α • Measure.dirac y'

/-- `y` and `y'` are adjacent elements of the chain `(Y, r)`: both lie in `Y`, `r y y'`, and no
element of `Y` lies strictly between them. With `y = y'` this holds for every `y ∈ Y` with
`r y y`. -/
def AdjIn (r : X → X → Prop) (Y : Set X) (y y' : X) : Prop :=
  y ∈ Y ∧ y' ∈ Y ∧ r y y' ∧ ∀ z ∈ Y, r y z → r z y' → z = y ∨ z = y'

/-- The lotteries supported on two adjacent elements of the chain `(Y, r)`
(arXiv:2602.20087v2, p. 24: `A := {a ∈ ∆(X⋆) : a ∈ ∆({x_{j−1}, x_j}) for some x_j ∈ X⋆}`). -/
def adjLotteries [MeasurableSpace X] (r : X → X → Prop) (Y : Set X) : Set (Measure X) :=
  {a | ∃ y y' : X, ∃ α : ℝ, AdjIn r Y y y' ∧ α ∈ Icc (0 : ℝ) 1 ∧ a = pairLottery y y' α}

end ScreeningFrontiers


