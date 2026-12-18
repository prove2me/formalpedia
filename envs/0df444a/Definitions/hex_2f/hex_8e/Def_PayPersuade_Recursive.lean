-- Prove2me | Definitions.hex_2f.hex_8e.Def_PayPersuade_Recursive
-- name    : PayPersuade_Recursive
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:39.243807+00:00
-- url     : https://prove2.me/theorems/2f8ef8e1-1647-5ebe-b56a-a1afed4693b0
-- title:
--   The functional equation (FE), its constraints, the promise set X, the sequential value, and exceptional histories
-- statement:
--   The recursive program (FE) of Appendix A (pp. 30–31). A choice {ρ, t, u′, α} consists of a posterior law ρ, a Borel transfer rule t(μ, a), Borel promises u′(μ, a, ŝ) and a recommendation kernel α. Its constraints are (IC) for ρ-a.e. μ, α(μ)-a.e. a and every a′; (PK) at promise ū; (BP) E_ρ[μ] = μ₀; and (BD): t ∈ [0, C] and −‖u‖ ≤ u′ ≤ uRFI(M(μ|ŝ)) + C almost everywhere. The objective is E[(1−δ)(v − k t) + δ W(u′, M(μ|ŝ))]. Also defined: X = {(ū, μ) : −‖u‖ ≤ ū ≤ uRFI(μ) + C}; "W solves (FE) on X" (W is the supremum of the objective at each point of X); the maximizer sets F(ū, μ₀); weak-* continuity of M and of Ψ (the law of μ|ŝ); the sequential value sup{V(σ) : σ obedient at μ₀, U(σ) ≥ ū}; the right derivative; and the exceptional sets H_ς(σ) of p. 33 (histories at which, with positive conditional probability, a positive transfer is followed by a later experiment that does not reveal the state).
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Appendix A, pp. 30–35

import Definitions.hex_84.hex_81.Def_PayPersuade_Core
set_option linter.unusedSectionVars false

/-!
# The recursive program (FE), its constraints, and exceptional histories
(arXiv:2503.06007v6, Appendix A, pp. 30–35)
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PayPersuade

variable {Θ A S : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace S]

/-! ## Weak-* continuity of `M` and `Ψ` -/

section WeakStar
variable [OpensMeasurableSpace Θ]

/-- `M : Δ(Θ) → Δ(Θ)` is weak-* continuous. -/
def Env.NextPriorContinuous (E : Env Θ A S) : Prop := Continuous E.nextPrior

/-- `Ψ : Δ(Θ) → Δ(Δ(Θ))` is weak-* continuous: integrals of bounded continuous functions of
the public posterior depend continuously on the prior. -/
def Env.PublicPosteriorContinuous (E : Env Θ A S) : Prop :=
  ∀ f : BoundedContinuousFunction (Belief Θ) ℝ,
    Continuous fun μ : Belief Θ => ∫ ν, f ν ∂(E.publicPosteriorLaw μ)

end WeakStar

/-! ## The program (FE) (pp. 30–31) -/

/-- A choice `{ρ, t, u', α}` in (FE): a posterior law `ρ`, a Borel transfer rule `t(μ, a)`,
Borel continuation promises `u'(μ, a, ŝ)`, and a recommendation kernel `α(μ)`. -/
structure FEChoice (Θ A S : Type*) [MeasurableSpace Θ] [MeasurableSpace A] [MeasurableSpace S]
    where
  ρ : Measure (Belief Θ)
  t : Belief Θ × A → ℝ
  u' : Belief Θ × A × S → ℝ
  α : Kernel (Belief Θ) A
  ρ_prob : IsProbabilityMeasure ρ
  α_markov : IsMarkovKernel α
  t_measurable : Measurable t
  u'_measurable : Measurable u'

attribute [instance] FEChoice.ρ_prob FEChoice.α_markov

namespace FEChoice

variable (E : Env Θ A S) (p : FEChoice Θ A S)

/-- The joint law of the recommendation `(μ, a)`: `μ ∼ ρ`, `a ∼ α(μ)`. -/
noncomputable def recLaw : Measure (Belief Θ × A) := p.ρ ⊗ₘ p.α

/-- The joint law of `(μ, a, ŝ)`: in addition `θ ∼ μ` and `ŝ ∼ Ŝ(θ)`. -/
noncomputable def jointLaw : Measure ((Belief Θ × A) × S) :=
  p.recLaw ⊗ₘ E.signalKernel.comap Prod.fst measurable_fst

/-- Receiver's payoff from obeying `(μ, a)` given the choice: left side of (IC). -/
noncomputable def obeyPayoff (μ : Belief Θ) (a : A) : ℝ :=
  ∫ s, (1 - E.δ) * (E.expU μ a + p.t (μ, a)) + E.δ * p.u' (μ, a, s) ∂(E.signalKernel μ)

/-- Receiver's payoff from deviating to `a'` at `μ`: right side of (IC). -/
noncomputable def _root_.PayPersuade.Env.deviatePayoff (μ : Belief Θ) (a' : A) : ℝ :=
  ∫ s, (1 - E.δ) * E.expU μ a' + E.δ * E.noInfoValue (E.nextPrior (E.bayes μ s))
    ∂(E.signalKernel μ)

/-- (IC): for `ρ`-a.e. `μ`, `α(μ)`-a.e. `a` and every `a' ∈ A`. -/
def IC : Prop := ∀ᵐ z ∂p.recLaw, ∀ a' : A, E.deviatePayoff z.1 a' ≤ p.obeyPayoff E z.1 z.2

/-- (PK): Receiver's expected payoff is at least the promise `ū`. -/
def PK (ū : ℝ) : Prop :=
  ū ≤ ∫ z, (1 - E.δ) * (E.expU z.1.1 z.1.2 + p.t z.1) + E.δ * p.u' (z.1.1, z.1.2, z.2)
    ∂(p.jointLaw E)

/-- (BP): `E_ρ[μ] = μ₀`. -/
def BP (μ₀ : Belief Θ) : Prop := (beliefKernel Θ) ∘ₘ p.ρ = (μ₀ : Measure Θ)

/-- (BD): `t ∈ [0, C]` and `-‖u‖ ≤ u'(μ, a, ŝ) ≤ uRFI(M(μ|ŝ)) + C` for a.e. `(μ, a, ŝ)`. -/
def BD : Prop :=
  (∀ x, 0 ≤ p.t x ∧ p.t x ≤ E.C) ∧
    ∀ᵐ z ∂p.jointLaw E, -supNorm E.u ≤ p.u' (z.1.1, z.1.2, z.2) ∧
      p.u' (z.1.1, z.1.2, z.2) ≤ E.uRFI (E.nextPrior (E.bayes z.1.1 z.2)) + E.C

/-- Feasibility of a choice at `(ū, μ₀)`. -/
def Feasible (ū : ℝ) (μ₀ : Belief Θ) : Prop := p.IC E ∧ p.PK E ū ∧ p.BP μ₀ ∧ p.BD E

/-- The objective of (FE) with continuation value function `W`. -/
noncomputable def objective (W : ℝ × Belief Θ → ℝ) : ℝ :=
  ∫ z, (1 - E.δ) * (E.expV z.1.1 z.1.2 - E.k * p.t z.1) +
      E.δ * W (p.u' (z.1.1, z.1.2, z.2), E.nextPrior (E.bayes z.1.1 z.2)) ∂(p.jointLaw E)

end FEChoice

namespace Env

variable (E : Env Θ A S)

/-- The set `X = {(ū, μ) : -‖u‖ ≤ ū ≤ uRFI(μ) + C}` of promises and priors allowed by (BD). -/
def promiseSet : Set (ℝ × Belief Θ) :=
  {x | -supNorm E.u ≤ x.1 ∧ x.1 ≤ E.uRFI x.2 + E.C}

/-- The values attainable in (FE) at `x = (ū, μ₀)` with continuation value `W`. -/
def feValues (W : ℝ × Belief Θ → ℝ) (x : ℝ × Belief Θ) : Set ℝ :=
  {w | ∃ p : FEChoice Θ A S, p.Feasible E x.1 x.2 ∧ p.objective E W = w}

/-- `W` solves (FE) on `X`: at every `x ∈ X`, `W x` is the supremum of the (FE) objective over
feasible choices. -/
def SolvesFE (W : ℝ × Belief Θ → ℝ) : Prop :=
  ∀ x ∈ E.promiseSet, IsLUB (E.feValues W x) (W x)

/-- `F(ū, μ₀)`: the maximizers of (FE) at `(ū, μ₀)` for the value function `V`. -/
def maximizers (V : ℝ × Belief Θ → ℝ) (ū : ℝ) (μ₀ : Belief Θ) : Set (FEChoice Θ A S) :=
  {p | p.Feasible E ū μ₀ ∧ p.objective E V = V (ū, μ₀)}

end Env

/-! ## The sequential problem -/

section Seq

variable [Nonempty A] [MeasurableEq A]

/-- Sender payoffs of obedient contracts at prior `μ₀` that give Receiver at least `ū`. -/
def seqValues (E : Env Θ A S) (ū : ℝ) (μ₀ : Belief Θ) : Set ℝ :=
  {w | ∃ c : Contract E μ₀, Obedient c (E.noInfoPenal μ₀) ∧
    ū ≤ recValue c (E.noInfoPenal μ₀) ∧ senValue c (E.noInfoPenal μ₀) = w}

/-- The value of the sequential problem `sup {V(σ) : σ obedient at μ₀, U(σ) ≥ ū}`.
By Lemma 1 (1) this is the Pareto frontier `V(ū, μ₀)` whenever `(ū, μ₀) ∈ X` (where the set is
nonempty and bounded above by `sup |v|`). -/
noncomputable def seqValue (E : Env Θ A S) (x : ℝ × Belief Θ) : ℝ :=
  sSup (seqValues E x.1 x.2)

/-- The right derivative `f'₊(x)` (Mathlib's derivative within `[x, ∞)`). -/
noncomputable def rightDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Ici x) x

/-! ## Exceptional histories and splicing (pp. 33–35) -/

variable {E : Env Θ A S} {μ₀ : Belief Θ}

/-- The exceptional set `H_ς(σ)` (p. 33): histories `h_ς` at which, with positive conditional
probability, a positive transfer is paid in period `ς` and some later experiment does not reveal
the state. -/
def exceptionalSet (c : Contract E μ₀) (pen : PenalCode Θ A S) (ς : ℕ) : Set (Hist Θ A S ς) :=
  {h | 0 < contLaw c pen RStrategy.obey ς h
    {x | 0 < transferFlow c ς x ∧ ∃ ς', ς < ς' ∧ ¬ FullyReveals (c.experiment ς' (x.hist ς'))}}

/-- A history `h_φ` succeeds a period-`ς` history in a set `B` (i.e. `h_φ ≿ h_ς` for some
`h_ς ∈ B`). -/
def SucceedsSome {ς φ : ℕ} (B : Set (Hist Θ A S ς)) (h : Hist Θ A S φ) : Prop :=
  ∃ hle : ς ≤ φ, Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hle h ∈ B

/-- Two contracts prescribe the same profile (experiment–recommendation law and transfer rule)
at a history. -/
def SameProfileAt (c c' : Contract E μ₀) {φ : ℕ} (h : Hist Θ A S φ) : Prop :=
  c.stage φ h = c'.stage φ h ∧ ∀ μ a, c.transfer φ (h, μ, a) = c'.transfer φ (h, μ, a)

end Seq

end PayPersuade


