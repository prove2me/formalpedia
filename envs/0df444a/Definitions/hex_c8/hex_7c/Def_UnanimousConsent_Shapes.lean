-- Prove2me | Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
-- name    : UnanimousConsent_Shapes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:11.196466+00:00
-- url     : https://prove2.me/theorems/c87c2a03-09df-59da-8a0f-d036bfa2b687
-- title:
--   Positive and negative alignment (Definition 2); threshold, interval and tail sets (Definition 3)
-- statement:
--   **Definition 2** (p. 16). Preferences are positively (negatively) aligned if $v(\theta,\lambda)$ is weakly increasing (decreasing) in $\theta$ on $\Theta$ for every $\lambda\in\Lambda$.
--
--   **Definition 3** (p. 16). The proposal states of a threshold test are $[\hat\theta,1]$; of an interval test $[\underline\theta,\bar\theta]$ with $\underline\theta<\bar\theta$; of a tail test $[-1,\underline\theta]\cup[\bar\theta,1]$ with $\underline\theta<\bar\theta$. They are written $\Theta\cap[\hat\theta,\infty)$, $\Theta\cap[\underline\theta,\bar\theta]$ and $\Theta\cap((-\infty,\underline\theta]\cup[\bar\theta,\infty))$, so endpoints may lie outside $[-1,1]$ (the note after Definition 3 and footnote 24: degenerate cases).
--
--   **Formalization Note.** "Increasing" is read as weakly increasing (it covers the strict reading).
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Definitions 2 and 3, p. 16 (PDF 17); footnote 24

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model

open Set

namespace UnanimousConsent

/-- Definition 2 (p. 16): preferences are positively aligned if `v(θ, λ)` is (weakly) increasing
in `θ` on `Θ` for every type `λ ∈ Λ`. -/
def Env.PositivelyAligned (E : Env) : Prop :=
  ∀ l ∈ E.Λ, MonotoneOn (fun θ => E.v θ l) stateSpace

/-- Definition 2 (p. 16): preferences are negatively aligned if `v(θ, λ)` is (weakly) decreasing
in `θ` on `Θ` for every type `λ ∈ Λ`. -/
def Env.NegativelyAligned (E : Env) : Prop :=
  ∀ l ∈ E.Λ, AntitoneOn (fun θ => E.v θ l) stateSpace

/-- The proposal states `[θ̂, 1]` of a threshold test (Definition 3(a), p. 16), as
`Θ ∩ [θ̂, ∞)`; the threshold may lie outside `[−1, 1]` (then the set is `Θ` or `∅`). -/
def thresholdSet (t : ℝ) : Set ℝ := stateSpace ∩ Ici t

/-- The proposal states `[θ, θ̄]` of an interval test (Definition 3(b), p. 16), as
`Θ ∩ [θ, θ̄]`; endpoints may lie outside `[−1, 1]` (a threshold test is the degenerate case
`θ̄ ≥ 1`). -/
def intervalSet (a b : ℝ) : Set ℝ := stateSpace ∩ Icc a b

/-- The proposal states `[−1, θ] ∪ [θ̄, 1]` of a tail test (Definition 3(c), p. 16, and
footnote 24), as `Θ ∩ ((−∞, θ] ∪ [θ̄, ∞))`; `θ < −1` excludes the left tail and `θ̄ > 1` the
right one. -/
def tailSet (a b : ℝ) : Set ℝ := stateSpace ∩ (Iic a ∪ Ici b)

/-- `Θ₁` is the proposal set of a threshold test. -/
def IsThresholdSet (Θ₁ : Set ℝ) : Prop := ∃ t : ℝ, Θ₁ = thresholdSet t

/-- `Θ₁` is the proposal set of an interval test (`θ < θ̄`). -/
def IsIntervalSet (Θ₁ : Set ℝ) : Prop := ∃ a b : ℝ, a < b ∧ Θ₁ = intervalSet a b

/-- `Θ₁` is the proposal set of a tail test (`θ < θ̄`). -/
def IsTailSet (Θ₁ : Set ℝ) : Prop := ∃ a b : ℝ, a < b ∧ Θ₁ = tailSet a b

end UnanimousConsent


