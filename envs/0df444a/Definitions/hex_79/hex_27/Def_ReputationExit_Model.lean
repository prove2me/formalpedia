-- Prove2me | Definitions.hex_79.hex_27.Def_ReputationExit_Model
-- name    : ReputationExit_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:01.644808+00:00
-- url     : https://prove2.me/theorems/7927de05-4891-5d6b-8e14-64139c3cd043
-- title:
--   Reputation game with endogenous exit: stage game, Nash correspondence, histories, equilibrium, payoffs and incentive compatibility
-- statement:
--   The stage game of Section 2.1 from primitives: $n$ short-run players with pure action spaces $A_i$, a long-run action set $C\subseteq\mathbb R$ containing $0$, short-run payoffs $u_i$, the long-run payoff $v$ conditional on survival, the survival probability $f$ and a public-signal kernel $\rho(y\mid a,c)$ on a finite signal set. Mixed profiles are products of probability measures; $N(\gamma)$ is the mixed Nash correspondence of p. 7 (the topological support of every $\alpha_i$ lies in player $i$'s argmax against $\alpha_{-i}$ and $\gamma$), and $f(\alpha,c)$, $f(\alpha,c)v(\alpha,c)$ are expectations (p. 8). These define a reduced environment (`Env`) on which everything about the repeated game is computed: the values $f v/(1-\delta f)$ of repeating a profile, $V_*=\sup_c\min_{\alpha\in N(c)}$, $V^*$, $V_0$, $\bar V_0$, lower and upper Stackelberg actions, strict and weak incentive compatibility of an action against a continuation value (Definition 2; with $\delta V$ and $\delta\bar V_0(\delta)$ for Definition B.1); histories $(y_s,c_s)_{s<t}$; strategies of the rational long-run type and of the short-run players; the committed type who always plays $c^*$; the laws of finite histories of each type and the unconditional law under the prior $\mu_0(\omega_R)=p$; Bayes' rule; the continuation payoff $\mathbb E\sum_t\delta^t v_t\prod_{s\le t}f_s$ computed recursively from the strategies ($\delta=1$ in the main text); sequential equilibrium (Definition 1: sequential rationality against every continuation strategy, short-run Nash replies to the posterior mixture, Bayes' rule on the support of the unconditional law, consistency through fully supported trembles of the rational type) and Markov perfection (equal posteriors give equal complete strategies); and the payoff extrema $\underline U,\bar U,\underline U^M,\bar U^M$. Standing assumptions (pp. 7-8) are stated separately: $C$ countable, $u$, $v$ bounded and continuous, $v\ge0$, $\rho$ a probability kernel measurable in $a$, $f$ continuous with values in $(0,1-\xi]$; $N(\beta c^*)$ connected; Assumption 1; and Definition 3 (an order on profiles making $f$ strictly decreasing, $v$ nonincreasing and $N(\beta c)$ decreasing in the strong set order). "Payoffs are weakly positive" is read as $v\ge0$, since the chain-store entrant (p. 18) and the dissidents (p. 20) have negative payoffs.
-- source:
--   arXiv:2404.18884v8, Sections 2-3, Definitions 1-3, Assumptions 1-2, pp. 7-14

import Mathlib

set_option autoImplicit false

/-!
# Reputation games with endogenous exit

Luo, *Reputation in the Shadow of Exit*, arXiv:2404.18884v8, Sections 2--3 (pp. 7--16).

The file has two layers.

* `Env R Y` is the reduced stage environment of the repeated game: a long-run action set
  `C ⊆ ℝ` containing `0`, a type `R` of short-run (mixed) profiles, the short-run Nash
  correspondence `resp γ = N(γ)`, and the expected survival `f(α,c)`, expected survival-weighted
  payoff `f(α,c)v(α,c)` and public-signal probabilities of a profile.  Everything about the
  repeated game -- histories, the induced laws of histories, Bayes posteriors, payoffs computed
  from strategies, sequential equilibrium, Markov perfection, payoff extrema, Stackelberg and
  static values, incentive compatibility -- is *defined* on `Env`.
* `StageGame n A Y` holds the primitives of Section 2.1 (finitely many short-run players with
  pure action spaces `A i`, the countable set `C`, payoffs `u`, `v`, survival `f`, signal kernel
  `ρ`).  `StageGame.toEnv` *computes* the environment: `N(γ)` is the mixed Nash correspondence of
  p. 7 and the profile values are expectations under the product of the mixed actions (p. 8).
  The regime-change application (Section 5) computes its own environment from its primitives in
  `Def_ReputationExit_Regime`.
-/

namespace ReputationExit

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

/-- `β` clipped to `[0,1]`. -/
def clip01 (β : ℝ) : ℝ := max 0 (min 1 β)

/-- The coin with probability `β` (clipped to `[0,1]`) of `true`. -/
def coin (β : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (clip01 β) else ENNReal.ofReal (1 - clip01 β))
    (by
      have h0 : 0 ≤ clip01 β := le_max_left _ _
      have h1 : clip01 β ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_add h0 (by linarith)]
      simp)

/-- The lottery on `C` putting probability `β` on `c` and `1-β` on `d` (`β` is clipped to
`[0,1]`; it is only used with `β ∈ [0,1]`). -/
def mixTwo {C : Set ℝ} (β : ℝ) (c d : C) : PMF C :=
  (coin β).map (fun b => if b then c else d)

/-- The posterior mixture `μ τ + (1-μ) δ_c`: the unconditional long-run stage strategy when the
short-run players assign probability `μ` to the rational type, who plays `τ`, and `1-μ` to the
committed type, who plays `c`. -/
def mixBelief {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c : C) : PMF C :=
  (coin μ).bind (fun b => if b then τ else PMF.pure c)

/-- Strong set order on subsets of a lattice: `S ≤ T` iff meets of elements stay in `S` and joins
stay in `T`. -/
def StrongSetLE {α : Type*} [Lattice α] (S T : Set α) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, s ⊓ t ∈ S ∧ s ⊔ t ∈ T

/-- The reduced stage environment of a reputation game with endogenous exit.  `resp γ` is the
short-run Nash correspondence `N(γ)` at the long-run mixed action `γ ∈ Δ(C)`; for a short-run
profile `r` and long-run action `c`, `surv r c = f(r,c)`, `pay r c = f(r,c) v(r,c)` (expected
survival-weighted stage payoff, p. 8), `sig r c y` is the probability of public signal `y`, and
`survSig r c y` the expectation of survival times the probability of `y` (the joint law of
survival and signal when the short-run profile is mixed). -/
structure Env (R Y : Type*) where
  C : Set ℝ
  zero_mem : (0 : ℝ) ∈ C
  resp : PMF C → Set R
  surv : R → C → ℝ
  pay : R → C → ℝ
  sig : R → C → Y → ℝ
  survSig : R → C → Y → ℝ

namespace Env

variable {R Y : Type*} (E : Env R Y)

/-- The long-run action `0`. -/
def zero : E.C := ⟨0, E.zero_mem⟩

/-- `βc`: probability `β` on `c` and `1-β` on `0` (p. 7). -/
def binary (β : ℝ) (c : E.C) : PMF E.C := mixTwo β c E.zero

/-! ## Stage values -/

/-- Value of repeating `(r,c)` forever at discount `δ`:
`∑_t δ^t f(r,c)^{t+1} v(r,c) = f v / (1 - δ f)` (p. 9; p. 39 for `δ < 1`). -/
def repeatedValue (δ : ℝ) (r : R) (c : E.C) : ℝ :=
  E.pay r c / (1 - δ * E.surv r c)

/-- `min_{α ∈ N(c)}` of the repeated value at `c`. -/
def lowerResp (δ : ℝ) (c : E.C) : ℝ :=
  sInf ((fun r => E.repeatedValue δ r c) '' E.resp (PMF.pure c))

/-- `max_{α ∈ N(c)}` of the repeated value at `c`. -/
def upperResp (δ : ℝ) (c : E.C) : ℝ :=
  sSup ((fun r => E.repeatedValue δ r c) '' E.resp (PMF.pure c))

/-- Lower Stackelberg payoff `V_* = sup_c min_{α ∈ N(c)} f v/(1-f)` (p. 9; `V_*(δ)`, p. 39). -/
def lowerStackelberg (δ : ℝ) : ℝ := sSup (Set.range (E.lowerResp δ))

/-- Upper Stackelberg payoff `V^*` (p. 9). -/
def upperStackelberg (δ : ℝ) : ℝ := sSup (Set.range (E.upperResp δ))

/-- `V_0`: the smallest payoff from repeating a static Nash profile at `0` (p. 8). -/
def lowerStatic (δ : ℝ) : ℝ := E.lowerResp δ E.zero

/-- `\bar V_0`: the largest payoff from repeating a static Nash profile at `0` (p. 8). -/
def upperStatic (δ : ℝ) : ℝ := E.upperResp δ E.zero

/-- `c` is a maximizer in `V_*` (a lower Stackelberg action, p. 9; `c*(δ)`, p. 39). -/
def IsLowerStackelbergAction (δ : ℝ) (c : E.C) : Prop :=
  ∀ d : E.C, E.lowerResp δ d ≤ E.lowerResp δ c

/-- `c` is a maximizer in `V^*` (an upper Stackelberg action, p. 9 and p. 27). -/
def IsUpperStackelbergAction (δ : ℝ) (c : E.C) : Prop :=
  ∀ d : E.C, E.upperResp δ d ≤ E.upperResp δ c

/-- The set of lower Stackelberg actions (`c*(δ)` of p. 39). -/
def stackelbergActions (δ : ℝ) : Set E.C := {c | E.IsLowerStackelbergAction δ c}

/-! ## Incentive compatibility (Definition 2, p. 10--11; Definition B.1, p. 42) -/

/-- Strict incentive compatibility of the action `c` with continuation value `V`: for all
`β ∈ [0,1]` and `α ∈ N(βc)`,
`f(α,c)[v(α,c) + δ V] > f(α,0)[v(α,0) + δ \bar V_0(δ)]`. -/
def StrictICAt (δ : ℝ) (c : E.C) (V : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β c),
    E.pay r E.zero + δ * (E.surv r E.zero * E.upperStatic δ) <
      E.pay r c + δ * (E.surv r c * V)

/-- The weak (`≥`) version of `StrictICAt`. -/
def WeakICAt (δ : ℝ) (c : E.C) (V : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ E.resp (E.binary β c),
    E.pay r E.zero + δ * (E.surv r E.zero * E.upperStatic δ) ≤
      E.pay r c + δ * (E.surv r c * V)

/-- `c*` incentive compatibility (Definition 2; with `δ = 1` in the main text). -/
def StrictIC (δ : ℝ) (cstar : E.C) : Prop := E.StrictICAt δ cstar (E.lowerStackelberg δ)

/-- Weak `c*` incentive compatibility (Definition 2). -/
def WeakIC (δ : ℝ) (cstar : E.C) : Prop := E.WeakICAt δ cstar (E.lowerStackelberg δ)

/-! ## The repeated game (Section 2.2) -/

/-- Time-`t` histories `h^t = (y_s, c_s)_{s<t}`, oldest first. -/
abbrev History := List (Y × E.C)

/-- A strategy profile: the rational long-run type's strategy `σ_L : H → Δ(C)` and the short-run
profile `{σ_i}_i : H → Π_i Δ(A_i)`. -/
structure Strategy where
  long : E.History → PMF E.C
  short : E.History → R

variable {E}

/-- The committed type `ω_c`, who plays `c` at every history. -/
def committed (c : E.C) : E.History → PMF E.C := fun _ => PMF.pure c

variable (E)

/-- Probability of the period transition `(y,c)` at history `h` when the long-run type uses `τ`. -/
def stepProb (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (yc : Y × E.C) : ℝ :=
  (τ h yc.2).toReal * E.sig (σS h) yc.2 yc.1

/-- Probability of the finite history `h` when the long-run player uses `τ` (the measure `P_σ`
of p. 9 for the rational type, or the committed type's law). -/
def histProb (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) : ℝ :=
  ∏ s : Fin h.length, E.stepProb τ σS (h.take s) (h.get s)

/-- Probability of `h` under the unconditional law `\bar P^σ` with prior `p = μ₀(ω_R)` on the
rational type and `1-p` on the committed type `ω_{c*}`. -/
def uncondProb (p : ℝ) (σ : E.Strategy) (cstar : E.C) (h : E.History) : ℝ :=
  p * E.histProb σ.long σ.short h + (1 - p) * E.histProb (committed cstar) σ.short h

/-- Bayes' rule `μ(·|h,σ)(ω_R)`. -/
def bayes (p : ℝ) (σ : E.Strategy) (cstar : E.C) (h : E.History) : ℝ :=
  p * E.histProb σ.long σ.short h / E.uncondProb p σ cstar h

/-- Likelihood of the long-run action record of `h` under `τ`. -/
def actionLik (τ : E.History → PMF E.C) (h : E.History) : ℝ :=
  ∏ s : Fin h.length, (τ (h.take s) (h.get s).2).toReal

/-- Posterior on the rational type computed from the long-run action record of `h`.  Signal
likelihoods are common to both types (both face the same short-run play), so this is the Bayes
posterior of a fully supported tremble. -/
def actionPosterior (p : ℝ) (τ : E.History → PMF E.C) (cstar : E.C) (h : E.History) : ℝ :=
  p * E.actionLik τ h / (p * E.actionLik τ h + (1 - p) * E.actionLik (committed cstar) h)

/-- Expected survival-weighted payoff of the current period at `h`. -/
def stageValue (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) : ℝ :=
  ∑' c : E.C, (τ h c).toReal * E.pay (σS h) c

/-- The expected period-`t` term `E[δ^t v(a_t,c_t) ∏_{s ≤ t} f(a_s,c_s)]` of the continuation
from `h`, computed recursively from the strategies. -/
def depthValue [Fintype Y] (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) :
    ℕ → E.History → ℝ
  | 0, h => E.stageValue τ σS h
  | t + 1, h => δ * ∑' c : E.C, ∑ y : Y,
      (τ h c).toReal * E.survSig (σS h) c y * depthValue δ τ σS t (h ++ [(y, c)])

/-- The long-run player's continuation payoff at `h`,
`E ∑_t δ^t v(a_t,c_t) ∏_{s≤t} f(a_s,c_s)` (p. 9 with `δ = 1`; Appendix B with `δ < 1`). -/
def contValue [Fintype Y] (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R)
    (h : E.History) : ℝ :=
  ∑' t : ℕ, E.depthValue δ τ σS t h

/-- The rational type's equilibrium payoff. -/
def eqPayoff [Fintype Y] (δ : ℝ) (σ : E.Strategy) : ℝ := E.contValue δ σ.long σ.short []

/-- Definition 1 (4), consistency: there are fully supported trembles `σⁿ_L` of the rational type
(the committed type is not perturbed) converging history-wise to `σ_L`, whose Bayes posteriors
converge history-wise to `μ`. -/
def IsConsistent (cstar : E.C) (p : ℝ) (σ : E.Strategy) (μ : E.History → ℝ) : Prop :=
  ∃ τn : ℕ → E.History → PMF E.C,
    (∀ n h c, 0 < τn n h c) ∧
    (∀ h c, Tendsto (fun n => (τn n h c).toReal) atTop (𝓝 (σ.long h c).toReal)) ∧
    (∀ h, Tendsto (fun n => E.actionPosterior p (τn n) cstar h) atTop (𝓝 (μ h)))

/-- Definition 1: `(σ, μ)` is a sequential equilibrium of the game with types `{ω_R, ω_{c*}}`,
prior `μ₀(ω_R) = p`, and discount `δ` (`δ = 1` in the main text).  `μ h` is the belief on `ω_R`. -/
def IsSequentialEquilibrium [Fintype Y] (cstar : E.C) (δ p : ℝ) (σ : E.Strategy)
    (μ : E.History → ℝ) : Prop :=
  (∀ h, μ h ∈ Set.Icc (0 : ℝ) 1) ∧
  -- (1) sequential rationality against every continuation strategy
  (∀ h (τ : E.History → PMF E.C),
    E.contValue δ τ σ.short h ≤ E.contValue δ σ.long σ.short h) ∧
  -- (2) short-run Nash best replies to the unconditional long-run strategy
  (∀ h, σ.short h ∈ E.resp (mixBelief (μ h) (σ.long h) cstar)) ∧
  -- (3) Bayes' rule on the support of the unconditional law
  (∀ h, 0 < E.uncondProb p σ cstar h → μ h = E.bayes p σ cstar h) ∧
  -- (4) consistency
  E.IsConsistent cstar p σ μ

/-- Markov perfect equilibrium: equal posteriors imply equal complete strategies. -/
def IsMarkovPerfect [Fintype Y] (cstar : E.C) (δ p : ℝ) (σ : E.Strategy)
    (μ : E.History → ℝ) : Prop :=
  E.IsSequentialEquilibrium cstar δ p σ μ ∧
  ∀ h h', μ h = μ h' → σ.long h = σ.long h' ∧ σ.short h = σ.short h'

/-- Rational-type payoffs of sequential equilibria. -/
def seqPayoffs [Fintype Y] (cstar : E.C) (δ p : ℝ) : Set ℝ :=
  {x | ∃ σ μ, E.IsSequentialEquilibrium cstar δ p σ μ ∧ x = E.eqPayoff δ σ}

/-- Rational-type payoffs of Markov perfect equilibria. -/
def markovPayoffs [Fintype Y] (cstar : E.C) (δ p : ℝ) : Set ℝ :=
  {x | ∃ σ μ, E.IsMarkovPerfect cstar δ p σ μ ∧ x = E.eqPayoff δ σ}

/-- `\underline U`. -/
def lowerSeq [Fintype Y] (cstar : E.C) (δ p : ℝ) : ℝ := sInf (E.seqPayoffs cstar δ p)
/-- `\bar U`. -/
def upperSeq [Fintype Y] (cstar : E.C) (δ p : ℝ) : ℝ := sSup (E.seqPayoffs cstar δ p)
/-- `\underline U^M`. -/
def lowerMarkov [Fintype Y] (cstar : E.C) (δ p : ℝ) : ℝ := sInf (E.markovPayoffs cstar δ p)
/-- `\bar U^M`. -/
def upperMarkov [Fintype Y] (cstar : E.C) (δ p : ℝ) : ℝ := sSup (E.markovPayoffs cstar δ p)

end Env

/-! ## The stage game from primitives (Section 2.1) -/

/-- Primitives of the stage game: `n` short-run players with pure action spaces `A i`, the
long-run action set `C ⊆ ℝ` containing `0`, short-run payoffs `u i`, the long-run payoff `v`
conditional on survival, the survival probability `f`, and the public-signal kernel `ρ(y|a,c)`. -/
structure StageGame (n : ℕ) (A : Fin n → Type*) (Y : Type*) where
  C : Set ℝ
  zero_mem : (0 : ℝ) ∈ C
  u : Fin n → (∀ i, A i) → ℝ → ℝ
  v : (∀ i, A i) → ℝ → ℝ
  f : (∀ i, A i) → ℝ → ℝ
  ρ : (∀ i, A i) → ℝ → Y → ℝ

/-- Mixed short-run profiles `α ∈ Π_i Δ(A_i)`. -/
abbrev MixedProfile {n : ℕ} (A : Fin n → Type*) [∀ i, MeasurableSpace (A i)] :=
  ∀ i, ProbabilityMeasure (A i)

/-- The product law of a mixed profile. -/
def profileMeasure {n : ℕ} {A : Fin n → Type*} [∀ i, MeasurableSpace (A i)]
    (α : MixedProfile A) : Measure (∀ i, A i) :=
  Measure.pi fun i => (α i : Measure (A i))

namespace StageGame

variable {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
variable (G : StageGame n A Y)

/-- `E_{a ∼ α} g(a)`. -/
def expect (α : MixedProfile A) (g : (∀ i, A i) → ℝ) : ℝ := ∫ a, g a ∂(profileMeasure α)

/-- `E_{a_{-i} ∼ α_{-i}} E_{c ∼ γ} u_i(b, a_{-i}, c)`. -/
def devPayoff (i : Fin n) (α : MixedProfile A) (γ : PMF G.C) (b : A i) : ℝ :=
  ∑' c : G.C, (γ c).toReal *
    ∫ a, G.u i (Function.update a i b) c ∂(profileMeasure α)

/-- `argmax_{a_i}` of player `i`'s expected payoff. -/
def bestReplies (i : Fin n) (α : MixedProfile A) (γ : PMF G.C) : Set (A i) :=
  {b | ∀ b', G.devPayoff i α γ b' ≤ G.devPayoff i α γ b}

/-- The Nash correspondence `N(γ) = {α | supp(α_i) ⊆ argmax_{a_i} ... for all i}` (p. 7). -/
def nash [∀ i, TopologicalSpace (A i)] (γ : PMF G.C) : Set (MixedProfile A) :=
  {α | ∀ i, (α i : Measure (A i)).support ⊆ G.bestReplies i α γ}

/-- The reduced environment computed from the primitives (expectations as in p. 8). -/
def toEnv [∀ i, TopologicalSpace (A i)] : Env (MixedProfile A) Y where
  C := G.C
  zero_mem := G.zero_mem
  resp := G.nash
  surv α c := expect α (fun a => G.f a c)
  pay α c := expect α (fun a => G.f a c * G.v a c)
  sig α c y := expect α (fun a => G.ρ a c y)
  survSig α c y := expect α (fun a => G.f a c * G.ρ a c y)

/-- Standing assumptions on `(C, u, v, ρ)` (pp. 7--8): `C` countable; `u` and `v` bounded and
continuous on `A × C`; the long-run payoff `v` weakly positive; `ρ(·|a,c)` a probability vector
measurable in `a`. -/
def StandingUV [∀ i, TopologicalSpace (A i)] : Prop :=
  G.C.Countable ∧
  (∀ i, Continuous fun x : (∀ j, A j) × G.C => G.u i x.1 x.2) ∧
  (∃ B : ℝ, ∀ i a, ∀ c ∈ G.C, |G.u i a c| ≤ B) ∧
  Continuous (fun x : (∀ j, A j) × G.C => G.v x.1 x.2) ∧
  (∃ B : ℝ, ∀ a, ∀ c ∈ G.C, |G.v a c| ≤ B) ∧
  (∀ a, ∀ c ∈ G.C, 0 ≤ G.v a c) ∧
  (∀ a, ∀ c ∈ G.C, ∀ y, 0 ≤ G.ρ a c y) ∧
  (∀ c ∈ G.C, ∀ y, Measurable fun a => G.ρ a c y)

/-- Standing assumptions on the survival function: `f` continuous with values in `(0, 1-ξ]`. -/
def StandingF [∀ i, TopologicalSpace (A i)] (ξ : ℝ) : Prop :=
  0 < ξ ∧ Continuous (fun x : (∀ j, A j) × G.C => G.f x.1 x.2) ∧
  ∀ a, ∀ c ∈ G.C, 0 < G.f a c ∧ G.f a c ≤ 1 - ξ

/-- All standing assumptions of pp. 7--8 on the primitives, for some `ξ > 0`. -/
def Standing [∀ i, TopologicalSpace (A i)] [Fintype Y] : Prop :=
  G.StandingUV ∧ (∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1) ∧ ∃ ξ, G.StandingF ξ

/-- Standing assumption (p. 7): `N(βc*)` is connected for every `β ∈ [0,1]`. -/
def ConnectedNash [∀ i, TopologicalSpace (A i)] [∀ i, OpensMeasurableSpace (A i)]
    (cstar : G.C) : Prop :=
  ∀ β ∈ Set.Icc (0 : ℝ) 1, IsPreconnected (G.toEnv.resp (G.toEnv.binary β cstar))

/-- Assumption 1: for every pure profile `a` and `m ≥ 0`,
`{0} = argmax_c f(a,c)[v(a,c)+m] = argmax_c v(a,c)`. -/
def Assumption1 : Prop :=
  ∀ a, ∀ m : ℝ, 0 ≤ m →
    {c ∈ G.C | ∀ d ∈ G.C, G.f a d * (G.v a d + m) ≤ G.f a c * (G.v a c + m)} = {0} ∧
    {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0}

/-- Definition 3: the profiles can be ordered (a lattice order on the profiles `N` ranges over,
pure profiles being degenerate lotteries) so that for each `c`, `f(·,c)` is strictly decreasing,
`v(·,c)` is nonincreasing, and `N(βc)` is decreasing in `β` in the strong set order. -/
def Monotone [∀ i, TopologicalSpace (A i)] : Prop :=
  ∃ L : Lattice (MixedProfile A),
    letI := L
    ∀ c : G.C,
      StrictAnti (fun α : MixedProfile A => G.toEnv.surv α c) ∧
      Antitone (fun α : MixedProfile A => expect α (fun a => G.v a c)) ∧
      ∀ β₁ ∈ Set.Icc (0 : ℝ) 1, ∀ β₂ ∈ Set.Icc (0 : ℝ) 1, β₁ ≤ β₂ →
        StrongSetLE (G.toEnv.resp (G.toEnv.binary β₂ c)) (G.toEnv.resp (G.toEnv.binary β₁ c))

/-- `N(0)` is single-valued. -/
def NashZeroSingleValued [∀ i, TopologicalSpace (A i)] : Prop :=
  ∃ α, G.toEnv.resp (PMF.pure G.toEnv.zero) = {α}

end StageGame

end

end ReputationExit


