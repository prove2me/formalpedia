-- Prove2me | Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
-- name    : SellSuppInfo_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:40.429645+00:00
-- url     : https://prove2.me/theorems/5883f002-f880-5390-a1e7-9999d5a23885
-- title:
--   Decision problem, signals, expected utilities and the value of supplemental information
-- statement:
--   A **decision problem** (p. 8) has finite states $\Omega$, finite actions $A$, a payoff $u:A\times\Omega\to\mathbb R$, a common prior $\mu_0$ with $\mu_0(\omega)>0$ for every $\omega$, and in each state a unique optimal action $a^*(\omega)$: $u(a^*(\omega),\omega)>u(a,\omega)$ for all $a\ne a^*(\omega)$.
--
--   A **signal** (Section 3.1) is a finite partition of $\Omega\times[0,1]$ into nonempty measurable sets (messages), where $[0,1]$ carries Lebesgue measure $\lambda$ independent of $\omega$. For a message $s$, $s(\omega)=\{x:(\omega,x)\in s\}$, $\mu(s\mid\omega)=\lambda(s(\omega))$ and $\mu(s)=\sum_\omega\mu(s\mid\omega)\mu_0(\omega)$. $\Pi$ is the set of all signals.
--
--   **Utilities** (eqs. (2)–(5)): the contribution of a message is $\mu(s)\,u(s)=\max_{a}\sum_\omega\mu_0(\omega)\mu(s\mid\omega)u(a,\omega)$; $U(\pi)=\sum_{s\in\pi}\mu(s)u(s)$; $U(\pi\vee\pi')=\sum_{s\in\pi,s'\in\pi'}\mu(s\cap s')u(s\cap s')$ (eq. (7)); $\bar U=\sum_\omega\mu_0(\omega)u(a^*(\omega),\omega)$; and the value of supplementing $\pi$ with $\pi'$ is $V(\pi'\mid\pi)=U(\pi\vee\pi')-U(\pi)$ (eq. (8)).
--
--   An **interim-action selection** $a(\cdot)$ picks for every message $s$ with $\mu(s)>0$ an action in $A^*(s)=\arg\max_a\sum_\omega\mu(\omega\mid s)u(a,\omega)$ (eq. (2)).
--
--   **Formalization Note** $[0,1]$ is `unitInterval` with its Lebesgue probability measure; a set is measurable when all its sections are Borel measurable (Ω is finite). The paper's messages are Lebesgue measurable; each agrees with a Borel set up to a null set, and every value depends on messages only through the measures of their sections, so no value changes. Expected utilities are written without dividing by $\mu(s)$, so a null message contributes $0$. The join (6) drops null intersections; only its value (7) is used, as a double sum over all pairs.
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Section 3, pp. 8–11, eqs. (1)–(8)

import Mathlib

namespace SellSuppInfo

/-!
# Decision problem, signals, utilities and the value of supplemental information

Skënderaj, *Selling Supplemental Information*, arXiv:2511.14103v3, Section 3 (pp. 8–11):
the model (p. 8), signals (Section 3.1, pp. 8–9, eq. (1)), the interim action and the
utilities (2)–(5) (p. 9), the join and the value of supplemental information (6)–(8) (p. 10).

**Formalization Note.**
* `Ω` and `A` are finite types; `u a ω` is the payoff `u(a, ω)`; `μ0` is a full-support prior
  (`0 < μ0 ω`, `∑ μ0 = 1`); `aStar ω` is the unique optimal action of state `ω`
  (`u (aStar ω) ω > u a ω` for every `a ≠ aStar ω`). `Ω` is nonempty (the prior sums to `1`), so
  `A` is nonempty as well (`aStar : Ω → A`).
* The extended state space `Ω × [0,1]` is `Ω × unitInterval`, with Mathlib's probability
  measure `volume` (Lebesgue measure) on `unitInterval`; `μ = μ0 ⊗ λ`.
  A subset `s` of `Ω × [0,1]` is measurable iff every section
  `s(ω) = {x | (ω, x) ∈ s}` is (`Ω` is finite and discrete); this is `SectionsMeasurable`.
  Mathlib's σ-algebra on `unitInterval` is the Borel one, while the paper's messages are
  Lebesgue measurable. Every Lebesgue-measurable set agrees with a Borel set up to a `λ`-null
  set, and every utility and value below depends on messages only through the measures of
  their sections (and of sections of their intersections), so restricting messages to Borel
  sets changes no value, no feasible menu and no type space up to this identification.
* `condProb s ω = λ(s(ω)) = μ(s | ω)`.
* A signal is a finite partition of `Ω × [0,1]` into nonempty measurable sets (messages),
  `Signal.msgs : Finset (Set (Ω × unitInterval))`; messages may have probability zero.
* The utilities are written without division:
  `msgValue s = max_a ∑_ω μ0(ω) μ(s|ω) u(a, ω) = μ(s) · u(s)` for a message with `μ(s) > 0`
  (posterior `μ(ω|s) = μ0(ω) μ(s|ω) / μ(s)`, eqs. (2)–(3)), and `0` for a null message, which
  contributes nothing to any expected utility. Hence `U π = ∑_{s∈π} μ(s) u(s)` is eq. (4).
  The maximum over the finite nonempty `A` is the real `⨆ a`.
* The join value (7) sums `msgValue (s ∩ s')` over all pairs `(s, s')`: pairs with
  `μ(s ∩ s') = 0` contribute `0`, and two distinct pairs never give the same positive-probability
  set (their intersections are disjoint), so this is `∑_{s∩s' ∈ π∨π'} μ(s∩s') u(s∩s')`.
  The join itself (6) drops null intersections and is a partition only up to a null set; it is
  therefore not built as a `Signal`, only its value is.
* `IsInterimSelection D a` says the map `a` from messages to actions is a selection of the
  argmax set `A*(s)` of (2) for every message with `μ(s) > 0` (for a null message the posterior
  is undefined and every action is allowed). The paper fixes an arbitrary such selection (p. 16).
-/

open MeasureTheory

/-- The decision problem of Section 3 (p. 8): finite states `Ω`, finite actions `A`, payoff
`u : A × Ω → ℝ`, a full-support common prior `μ0`, and the unique optimal action `aStar ω` of
each state. -/
structure DecisionProblem (Ω A : Type*) [Fintype Ω] [Fintype A] where
  /-- payoff `u(a, ω)` -/
  u : A → Ω → ℝ
  /-- the common prior `μ0 ∈ Δ(Ω)` -/
  μ0 : Ω → ℝ
  μ0_pos : ∀ ω, 0 < μ0 ω
  μ0_sum : ∑ ω, μ0 ω = 1
  /-- the optimal action `a*(ω)` -/
  aStar : Ω → A
  aStar_unique : ∀ ω a, a ≠ aStar ω → u a ω < u (aStar ω) ω

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

/-- The section `s(ω) = {x ∈ [0,1] | (ω, x) ∈ s}` (p. 8). -/
def sec (s : Set (Ω × unitInterval)) (ω : Ω) : Set unitInterval :=
  {x | (ω, x) ∈ s}

/-- A subset of `Ω × [0,1]` is measurable: every section is Borel measurable. -/
def SectionsMeasurable (s : Set (Ω × unitInterval)) : Prop :=
  ∀ ω, MeasurableSet (sec s ω)

/-- `μ(s | ω) = λ(s(ω))` (p. 8). -/
noncomputable def condProb (s : Set (Ω × unitInterval)) (ω : Ω) : ℝ :=
  (volume (sec s ω)).toReal

/-- `P` is a finite partition of the event `E` into nonempty measurable sets. -/
def IsPartitionOf (P : Finset (Set (Ω × unitInterval))) (E : Set (Ω × unitInterval)) : Prop :=
  (∀ p ∈ P, p.Nonempty ∧ SectionsMeasurable p) ∧
    (P : Set (Set (Ω × unitInterval))).PairwiseDisjoint id ∧
    (⋃ p ∈ P, p) = E

/-- A signal (Section 3.1, p. 8): a finite partition of `Ω × [0,1]` into nonempty measurable
sets, its messages. `Signal Ω` is the set `Π` of all signals. -/
structure Signal (Ω : Type*) [Fintype Ω] where
  /-- the messages of the signal -/
  msgs : Finset (Set (Ω × unitInterval))
  isPartition : IsPartitionOf msgs Set.univ

/-- `μ(s) = ∑_ω μ(s | ω) μ0(ω)` (p. 8). -/
noncomputable def prob (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval)) : ℝ :=
  ∑ ω, condProb s ω * D.μ0 ω

/-- The unnormalized expected payoff `∑_ω μ0(ω) μ(s|ω) u(a, ω) = μ(s) · ∑_ω μ(ω|s) u(a, ω)` of
action `a` at message `s`. -/
noncomputable def payoffAt (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval)) (a : A) : ℝ :=
  ∑ ω, D.μ0 ω * condProb s ω * D.u a ω

/-- `μ(s) · u(s) = max_a ∑_ω μ0(ω) μ(s|ω) u(a, ω)` (eqs. (2)–(3), p. 9): the contribution of
message `s` to the expected utility (`0` for a null message). -/
noncomputable def msgValue (D : DecisionProblem Ω A) (s : Set (Ω × unitInterval)) : ℝ :=
  ⨆ a : A, payoffAt D s a

/-- `U(π) = ∑_{s∈π} μ(s) u(s)`, eq. (4), p. 9. -/
noncomputable def U (D : DecisionProblem Ω A) (π : Signal Ω) : ℝ :=
  ∑ s ∈ π.msgs, msgValue D s

/-- `U(π ∨ π') = ∑_{s∈π, s'∈π', μ(s∩s')>0} μ(s ∩ s') u(s ∩ s')`, eq. (7), p. 10. -/
noncomputable def Ujoin (D : DecisionProblem Ω A) (π π' : Signal Ω) : ℝ :=
  ∑ s ∈ π.msgs, ∑ s' ∈ π'.msgs, msgValue D (s ∩ s')

/-- `Ū = ∑_ω μ0(ω) u(a*(ω), ω)`, eq. (5), p. 9: the expected utility from always taking the
optimal action. -/
noncomputable def Ubar (D : DecisionProblem Ω A) : ℝ :=
  ∑ ω, D.μ0 ω * D.u (D.aStar ω) ω

/-- The value of supplementing `π` with `π'`: `V(π' | π) = U(π ∨ π') − U(π)`, eq. (8), p. 10
(and Section 3.2, p. 11: `V(σ(π̂) | π) = U(σ(π̂) ∨ π) − U(π)`). -/
noncomputable def V (D : DecisionProblem Ω A) (π' π : Signal Ω) : ℝ :=
  Ujoin D π' π - U D π

/-- `a` is an interim-action selection (eq. (2), p. 9; p. 16): for every message `s`, `a s`
maximizes `∑_ω μ(ω|s) u(·, ω)` whenever `μ(s) > 0`. Written without division; for a null
message every action qualifies. -/
def IsInterimSelection (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A) : Prop :=
  ∀ s b, payoffAt D s b ≤ payoffAt D s (a s)

end SellSuppInfo


