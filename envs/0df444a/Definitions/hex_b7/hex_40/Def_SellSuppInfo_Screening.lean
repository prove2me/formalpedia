-- Prove2me | Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening
-- name    : SellSuppInfo_Screening
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:34.203483+00:00
-- url     : https://prove2.me/theorems/b740af7f-7799-55d3-9eb3-8732af669b37
-- title:
--   Menus, (IC), (IR), full surplus extraction (Definition 1) and the min–max value of (10)
-- statement:
--   For a type space $\mathcal T\subseteq\Pi$, a **menu** $\{(\sigma(\pi),t(\pi))\}_{\pi\in\mathcal T}$ assigns a signal and a price to each report. It is **feasible** if (IC) $V(\sigma(\pi)\mid\pi)-t(\pi)\ge V(\sigma(\hat\pi)\mid\pi)-t(\hat\pi)$ for all $\pi,\hat\pi\in\mathcal T$ and (IR) $V(\sigma(\pi)\mid\pi)-t(\pi)\ge0$ for all $\pi\in\mathcal T$ (Section 3.2).
--
--   **Definition 1** (p. 15). The data broker extracts the full surplus on a finite $\mathcal T$ if there is a feasible menu with $U(\sigma^*(\pi)\vee\pi)=\bar U$ and $t^*(\pi)=\bar U-U(\pi)$ for every $\pi\in\mathcal T$.
--
--   **Eq. (10)** (p. 15). $\underline V(\pi)=\min_{\tilde\pi\in\Pi}\max_{\pi'\in\mathcal T}V(\tilde\pi\mid\pi')$ subject to $U(\tilde\pi\vee\pi)=\bar U$; it is defined as the infimum of the feasible values $\max_{\pi'\in\mathcal T}V(\tilde\pi\mid\pi')$ (Lemma 1 states the infimum is attained).
--
--   **Formalization Note** The menu is a pair of functions on all signals; only values on $\mathcal T$ matter. The distribution $F$ over types enters neither feasibility nor Definition 1. The feasible set of (10) is nonempty (the fully revealing signal) and its values are nonnegative, so the infimum is not a junk value.
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Section 3.2 (pp. 11–12), Definition 1 and eq. (10), p. 15

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model

namespace SellSuppInfo

/-!
# Menus, feasibility, full surplus extraction and the min–max value `V̲(π)`

Skënderaj, *Selling Supplemental Information*, arXiv:2511.14103v3: the data broker's problem
(Section 3.2, pp. 11–12: menu, (IC), (IR)), Definition 1 (full surplus extraction, p. 15) and
eq. (10) (`V̲(π)`, p. 15).

**Formalization Note.**
* A type space is a set `T : Set (Signal Ω)`; the results of Section 4 assume it finite
  (`T.Finite` in the theorems).
* A menu (direct mechanism) `{(σ(π), t(π))}_{π∈T}` is a pair of functions
  `σ : Signal Ω → Signal Ω`, `t : Signal Ω → ℝ`; only their values on `T` matter.
* `IsFeasibleMenu D T σ t` is (IC) ∧ (IR) with reports restricted to `T`.
  The distribution `F` over types plays no role in feasibility or in Definition 1.
* `maxValue D T π̃ = max_{π'∈T} V(π̃ | π')` is the real `⨆` over the finite set `T`
  (bounded since finite; `T ∋ π` is nonempty in every use).
* `Vlow D T π` is `V̲(π)` of eq. (10) (printed with an underline), the infimum of
  `maxValue D T π̃` over the signals `π̃` with `U(π̃ ∨ π) = Ū`. The feasible set is nonempty
  (the fully revealing signal) and every value is `≥ 0` (a join weakly raises expected utility),
  so the infimum is the true one; Lemma 1 states it is attained.
-/

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

/-- (IC) and (IR) of Section 3.2 (pp. 11–12) for the menu `{(σ(π), t(π))}_{π∈T}`. -/
def IsFeasibleMenu (D : DecisionProblem Ω A) (T : Set (Signal Ω))
    (σ : Signal Ω → Signal Ω) (t : Signal Ω → ℝ) : Prop :=
  (∀ π ∈ T, ∀ πr ∈ T, V D (σ πr) π - t πr ≤ V D (σ π) π - t π) ∧
    (∀ π ∈ T, 0 ≤ V D (σ π) π - t π)

/-- Definition 1 (p. 15): the data broker extracts the full surplus on the type space `T` if
some feasible menu gives every type `π ∈ T` a signal with `U(σ*(π) ∨ π) = Ū` at the price
`t*(π) = Ū − U(π)`. -/
def FullSurplusExtraction (D : DecisionProblem Ω A) (T : Set (Signal Ω)) : Prop :=
  ∃ (σ : Signal Ω → Signal Ω) (t : Signal Ω → ℝ), IsFeasibleMenu D T σ t ∧
    ∀ π ∈ T, Ujoin D (σ π) π = Ubar D ∧ t π = Ubar D - U D π

/-- `max_{π'∈T} V(π̃ | π')`, the highest value of `π̃` across the types of `T`. -/
noncomputable def maxValue (D : DecisionProblem Ω A) (T : Set (Signal Ω)) (πt : Signal Ω) : ℝ :=
  ⨆ π' : T, V D πt π'

/-- The values `max_{π'∈T} V(π̃ | π')` of the signals feasible in (10):
`U(π̃ ∨ π) = Ū`. -/
def minmaxValues (D : DecisionProblem Ω A) (T : Set (Signal Ω)) (π : Signal Ω) : Set ℝ :=
  {v | ∃ πt : Signal Ω, Ujoin D πt π = Ubar D ∧ maxValue D T πt = v}

/-- `V̲(π) = min_{π̃∈Π} max_{π'∈T} V(π̃ | π')` subject to `U(π̃ ∨ π) = Ū`, eq. (10), p. 15. -/
noncomputable def Vlow (D : DecisionProblem Ω A) (T : Set (Signal Ω)) (π : Signal Ω) : ℝ :=
  sInf (minmaxValues D T π)

end SellSuppInfo


