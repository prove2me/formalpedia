-- Prove2me | Definitions.hex_84.hex_81.Def_PayPersuade_Core
-- name    : PayPersuade_Core
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:04.965408+00:00
-- url     : https://prove2.me/theorems/8481f3b4-3183-5f3a-8b95-02291b3e1a8e
-- title:
--   The dynamic paying-and-persuading model: environment, contracts, the law of play, payoffs, obedience, optimality, Definition 1
-- statement:
--   The model of §2 and §6.1, built from its primitives. Θ and A are compact metric spaces with Borel σ-algebras, u and v jointly continuous, δ ∈ (0,1), k > 0, and C ≥ 2‖u‖/(δ(1−δ)) with ‖u‖ the sup-norm. The state evolves by a Markov kernel M̄, an exogenous public signal Ŝ is observed after each action, and μ|ŝ is a fixed jointly Borel version of Bayes' rule; the next prior is M(μ|ŝ). The i.i.d. model of §2 is M̄ ≡ μ₀ with a one-point signal space.
--
--   A contract assigns to every history a joint law of (posterior, recommended action) whose posterior marginal is Bayes-plausible at the current prior, and a Borel transfer rule t(h)(μ, a) ∈ [0, C] paid when Receiver obeys. Histories record posterior, recommendation, action taken, public signal and a uniform public randomization draw. A Receiver strategy is any Borel behaviour strategy. After a deviation the penal code applies: no information (the posterior is the prior) and no transfers. The law of play is the Ionescu–Tulcea trajectory law. Payoffs are normalized discounted sums (1−δ)Σδ^τ of E_μ[u(a,θ)] + t and E_μ[v(a,θ)] − k t. A contract is obedient if, for every τ and almost every on-path history, obeying is optimal against every Receiver strategy. It is optimal if it is obedient and maximizes Sender's payoff over all obedient contracts. V*(μ₀, δ) is the supremum of that payoff. Definition 1 (transfers are a last resort): for τ < ς, almost surely, a positive transfer in period τ implies that the period-ς experiment reveals the state. The module also defines the outcome laws Q_ς, U (no information), uRFI (full information), and the interim obedience constraint.
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, §2 and §6.1, pp. 7–10 and 22–23

import Mathlib
set_option linter.unusedSectionVars false

/-!
# Paying and Persuading — the dynamic contracting model (arXiv:2503.06007v6, §2 and §6.1)

Everything below is built from the primitives of the paper:

* compact metric state and action spaces `Θ`, `A` with their Borel σ-algebras;
* jointly continuous Bernoulli payoffs `u` (Receiver) and `v` (Sender);
* a common discount factor `δ ∈ (0,1)`, a per-unit transfer cost `k > 0` and a transfer cap
  `C ≥ 2‖u‖ / (δ(1-δ))` (footnote 11, p. 7);
* a state-transition kernel `M̄ : Θ → Δ(Θ)`, a public signal kernel `Ŝ : Θ → Δ(Ŝ)` and a fixed
  jointly Borel version `μ|ŝ` of Bayes' rule (§6.1, pp. 22–23). The i.i.d. model of §2 is the
  special case `M̄ ≡ μ₀` with a trivial signal space.

A *contract* is a Borel Sender strategy: at every (public) history it chooses a law of
(posterior belief, recommended action) whose posterior marginal is Bayes-plausible at the
current prior (Kamenica–Gentzkow representation, footnote 17), and a Borel transfer rule with
values in `[0, C]`. A public randomization device is drawn every period (footnote 9) and is
recorded in the history. Receiver strategies are arbitrary Borel behaviour strategies; after a
deviation the contract plays the penal code (no information and no transfers, p. 9; for
§6.2 the least-informative feasible experiment). The law of play is obtained from the
Ionescu–Tulcea theorem (`ProbabilityTheory.Kernel.traj`, footnote 16).

Time indexing of trajectories: coordinate `0` carries the period-0 public draw (its other
fields are a fixed dummy); coordinate `n + 1` is the record of period `n`, namely
`(posterior μₙ, recommendation aₙ, action bₙ, public signal ŝₙ, public draw ωₙ₊₁)`.
A period-`n` history is the restriction of a trajectory to coordinates `≤ n`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PayPersuade

/-! ## Beliefs and experiments -/

/-- Beliefs `Δ(Θ)`, i.e. Borel probability measures on the state space, with the weak-*
topology (Mathlib's topology on `ProbabilityMeasure`). -/
abbrev Belief (Θ : Type*) [MeasurableSpace Θ] := ProbabilityMeasure Θ

/-- The tautological kernel `μ ↦ μ` from beliefs to states. -/
noncomputable def beliefKernel (Θ : Type*) [MeasurableSpace Θ] : Kernel (Belief Θ) Θ where
  toFun μ := (μ : Measure Θ)
  measurable' := measurable_subtype_coe

instance (Θ : Type*) [MeasurableSpace Θ] : IsMarkovKernel (beliefKernel Θ) :=
  ⟨fun μ => show IsProbabilityMeasure (μ : Measure Θ) from inferInstance⟩

/-- Bayes plausibility (p. 7): `ρ` is a probability law on posteriors with barycenter `p`,
i.e. `E_ρ[μ] = p` as measures on `Θ`. -/
def IsBayesPlausible {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure (Belief Θ)) (p : Belief Θ) :
    Prop :=
  IsProbabilityMeasure ρ ∧ ((beliefKernel Θ) ∘ₘ ρ = (p : Measure Θ))

/-- An experiment *reveals the state* (p. 10) if it only supports degenerate posteriors. -/
def FullyReveals {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure (Belief Θ)) : Prop :=
  ∀ᵐ μ : Belief Θ ∂ρ, ∃ θ : Θ, (μ : Measure Θ) = Measure.dirac θ

/-- The signal space `Ŝ` is (isomorphic to) a subset of a standard Borel space, carrying the
subspace σ-algebra (pp. 7, 22). -/
def IsSubsetOfStandardBorel (S : Type*) [mS : MeasurableSpace S] : Prop :=
  ∃ (Y : Type) (mY : MeasurableSpace Y) (_ : @StandardBorelSpace Y mY) (f : S → Y),
    Function.Injective f ∧ mS = MeasurableSpace.comap f mY

/-- The sup-norm `‖u‖ = sup_{a,θ} |u(a,θ)|`. For a continuous `u` on a compact space the
supremum is over a bounded set. -/
noncomputable def supNorm {A Θ : Type*} (u : A → Θ → ℝ) : ℝ :=
  ⨆ p : A × Θ, |u p.1 p.2|

/-! ## The environment -/

/-- The primitives of the §6.1 environment (the §2 environment is the case `trans ≡ μ₀`,
`S = Unit`). Topological and measurable structure of `Θ`, `A` are instance arguments. -/
structure Env (Θ A S : Type*) [TopologicalSpace Θ] [MeasurableSpace Θ]
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace S] where
  /-- Receiver's Bernoulli payoff `u(a, θ)`. -/
  u : A → Θ → ℝ
  /-- Sender's Bernoulli payoff `v(a, θ)`. -/
  v : A → Θ → ℝ
  u_continuous : Continuous fun p : A × Θ => u p.1 p.2
  v_continuous : Continuous fun p : A × Θ => v p.1 p.2
  /-- The common discount factor. -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt_one : δ < 1
  /-- Sender's cost of transferring one unit of payoff. -/
  k : ℝ
  k_pos : 0 < k
  /-- The transfer cap `C`. -/
  C : ℝ
  C_ge : 2 * supNorm u / (δ * (1 - δ)) ≤ C
  /-- The state-transition kernel `M̄ : Θ → Δ(Θ)`. -/
  trans : Kernel Θ Θ
  trans_markov : IsMarkovKernel trans
  /-- The exogenous public signal `Ŝ : Θ → Δ(Ŝ)`. -/
  sig : Kernel Θ S
  sig_markov : IsMarkovKernel sig
  /-- A fixed version `(μ, ŝ) ↦ μ|ŝ` of Bayes' rule. -/
  bayes : Belief Θ → S → Belief Θ
  bayes_measurable : Measurable (Function.uncurry bayes)
  /-- `μ|ŝ` is a version of the conditional law of `θ` given `ŝ` when `θ ∼ μ`, `ŝ ∼ Ŝ(θ)`. -/
  bayes_spec : ∀ (μ : Belief Θ) (B : Set Θ), MeasurableSet B → ∀ D : Set S, MeasurableSet D →
    ∫⁻ s in D, (bayes μ s : Measure Θ) B ∂(sig ∘ₘ (μ : Measure Θ)) =
      ∫⁻ θ in B, sig θ D ∂(μ : Measure Θ)

attribute [instance] Env.trans_markov Env.sig_markov

variable {Θ A S : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace S]

namespace Env

variable (E : Env Θ A S)

/-- `M : Δ(Θ) → Δ(Θ)`, the linear belief operator `ν ↦ ∫ M̄(·|θ) ν(dθ)` (p. 22). -/
noncomputable def nextPrior (ν : Belief Θ) : Belief Θ :=
  ⟨E.trans ∘ₘ (ν : Measure Θ), inferInstance⟩

/-- The kernel `μ ↦ law of ŝ` when `θ ∼ μ` and `ŝ ∼ Ŝ(θ)`. -/
noncomputable def signalKernel : Kernel (Belief Θ) S := E.sig ∘ₖ beliefKernel Θ

instance : IsMarkovKernel E.signalKernel := by unfold signalKernel; infer_instance

/-- `Ψ(μ)`: the law of the public posterior `μ|ŝ` (p. 31). -/
noncomputable def publicPosteriorLaw (μ : Belief Θ) : Measure (Belief Θ) :=
  (E.signalKernel μ).map (E.bayes μ)

/-- `E_μ[u(a, θ)]`. -/
noncomputable def expU (μ : Belief Θ) (a : A) : ℝ := ∫ θ, E.u a θ ∂(μ : Measure Θ)

/-- `E_μ[v(a, θ)]`. -/
noncomputable def expV (μ : Belief Θ) (a : A) : ℝ := ∫ θ, E.v a θ ∂(μ : Measure Θ)

/-- Receiver's static no-transfer value of a belief, `max_a E_μ[u(a, θ)]`. -/
noncomputable def staticValue (μ : Belief Θ) : ℝ := ⨆ a : A, E.expU μ a

/-- The belief chain without information: from prior `p`, draw `ŝ` and move to `M(p|ŝ)`. -/
noncomputable def noInfoKernel : Kernel (Belief Θ) (Belief Θ) :=
  (Kernel.id ×ₖ E.signalKernel).map fun x => E.nextPrior (E.bayes x.1 x.2)

/-- `n`-fold iterate of a kernel. -/
noncomputable def kernelIter {α : Type*} [MeasurableSpace α] (K : Kernel α α) : ℕ → Kernel α α
  | 0 => Kernel.id
  | n + 1 => K ∘ₖ kernelIter K n

/-- `U(μ)`: Receiver's value with no information and no transfers (p. 30), i.e. the bounded
solution of `U(μ) = (1-δ) max_a E_μ u(a,θ) + δ E_μ U(M(μ|ŝ))`, written as its Neumann series
along the no-information belief chain. -/
noncomputable def noInfoValue (μ : Belief Θ) : ℝ :=
  (1 - E.δ) * ∑' j : ℕ, E.δ ^ j * ∫ p, E.staticValue p ∂(kernelIter E.noInfoKernel j μ)

/-- `uRFI(μ)`: Receiver's value from full information and no transfers (pp. 30, 33),
`(1-δ) Σ_j δ^j E_{M^j μ}[max_a u(a,θ)]`. -/
noncomputable def uRFI (μ : Belief Θ) : ℝ :=
  (1 - E.δ) * ∑' j : ℕ, E.δ ^ j * ∫ θ, (⨆ a : A, E.u a θ) ∂((E.nextPrior^[j] μ : Belief Θ) :
    Measure Θ)

/-- The i.i.d. case: the state is redrawn from `μ₀` every period. -/
def IsIID (μ₀ : Belief Θ) : Prop := ∀ θ, E.trans θ = (μ₀ : Measure Θ)

end Env

/-! ## Histories -/

/-- One period's record: posterior `μ`, recommendation `a`, action taken `b`, public signal
`ŝ`, and the public randomization draw for the next period. -/
abbrev Rec (Θ A S : Type*) [MeasurableSpace Θ] := Belief Θ × A × A × S × unitInterval

namespace Rec
variable {Θ A S : Type*} [MeasurableSpace Θ]
/-- The posterior induced in the period. -/
def post (r : Rec Θ A S) : Belief Θ := r.1
/-- The recommended action. -/
def recAct (r : Rec Θ A S) : A := r.2.1
/-- The action Receiver took. -/
def act (r : Rec Θ A S) : A := r.2.2.1
/-- The public exogenous signal. -/
def pubSig (r : Rec Θ A S) : S := r.2.2.2.1
end Rec

/-- Histories of length `n`: coordinates `0, …, n` of a trajectory. -/
abbrev Hist (Θ A S : Type*) [MeasurableSpace Θ] (n : ℕ) := (i : Finset.Iic n) → Rec Θ A S

/-- Full trajectories. -/
abbrev Path (Θ A S : Type*) [MeasurableSpace Θ] := ℕ → Rec Θ A S

/-- The most recent record of a history. -/
def Hist.last {n : ℕ} (h : Hist Θ A S n) : Rec Θ A S := h ⟨n, Finset.mem_Iic.2 le_rfl⟩

/-- Extend a period-`n` history by the record of period `n`. -/
def Hist.append {n : ℕ} (h : Hist Θ A S n) (r : Rec Θ A S) : Hist Θ A S (n + 1) :=
  fun i => if hi : (i : ℕ) ≤ n then h ⟨i, Finset.mem_Iic.2 hi⟩ else r

/-- The period-`n` history of a trajectory. -/
def Path.hist (x : Path Θ A S) (n : ℕ) : Hist Θ A S n := Preorder.frestrictLe n x

/-- The record of period `n` along a trajectory. -/
def Path.rec (x : Path Θ A S) (n : ℕ) : Rec Θ A S := x (n + 1)

/-- A history is off path if Receiver has disobeyed some recommendation. -/
def Deviated {n : ℕ} (h : Hist Θ A S n) : Prop := ∃ i, (h i).recAct ≠ (h i).act

/-- The prior `μ(hₙ)` at a history: `μ₀` in period 0, and `M(μ|ŝ)` after a period whose
posterior was `μ` and public signal `ŝ` (p. 22). -/
noncomputable def Env.priorAt (E : Env Θ A S) (μ₀ : Belief Θ) : (n : ℕ) → Hist Θ A S n → Belief Θ
  | 0, _ => μ₀
  | _ + 1, h => E.nextPrior (E.bayes h.last.post h.last.pubSig)

/-! ### Measurability facts needed to build the kernels -/

lemma Env.measurable_nextPrior (E : Env Θ A S) : Measurable E.nextPrior :=
  ((Measure.measurable_bind' E.trans.measurable).comp measurable_subtype_coe).subtype_mk

lemma Env.measurable_priorAt (E : Env Θ A S) (μ₀ : Belief Θ) (n : ℕ) :
    Measurable (E.priorAt μ₀ n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    have hl : Measurable fun h : Hist Θ A S (n + 1) => h.last := measurable_pi_apply _
    exact E.measurable_nextPrior.comp
      (E.bayes_measurable.comp ((measurable_fst.comp hl).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hl))))))

lemma measurableSet_deviated [MeasurableEq A] (n : ℕ) :
    MeasurableSet {h : Hist Θ A S n | Deviated h} := by
  have : {h : Hist Θ A S n | Deviated h} =
      ⋃ i : Finset.Iic n, {h | (h i).recAct ≠ (h i).act} := by
    ext h; simp [Deviated]
  rw [this]
  refine MeasurableSet.iUnion fun i => ?_
  have hm : Measurable fun h : Hist Θ A S n => ((h i).recAct, (h i).act) :=
    ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply i)).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply i))
  exact (hm measurableSet_diagonal).compl

/-! ## Contracts and Receiver strategies -/

/-- A contract at initial prior `μ₀` (pp. 8–9): Borel Sender stage strategies and Borel
transfer rules at every history. `stage n h` is the joint law of (posterior, recommended
action) at history `h`; its posterior marginal must be Bayes-plausible at the prior `μ(h)`.
`transfer n (h, μ, a) ∈ [0, C]` is paid if Receiver obeys the recommendation `(μ, a)`. -/
structure Contract (E : Env Θ A S) (μ₀ : Belief Θ) where
  stage : (n : ℕ) → Kernel (Hist Θ A S n) (Belief Θ × A)
  stage_markov : ∀ n, IsMarkovKernel (stage n)
  bayesPlausible : ∀ n (h : Hist Θ A S n),
    (beliefKernel Θ) ∘ₘ (stage n h).map Prod.fst = (E.priorAt μ₀ n h : Measure Θ)
  transfer : (n : ℕ) → Hist Θ A S n × Belief Θ × A → ℝ
  transfer_measurable : ∀ n, Measurable (transfer n)
  transfer_nonneg : ∀ n x, 0 ≤ transfer n x
  transfer_le : ∀ n x, transfer n x ≤ E.C

attribute [instance] Contract.stage_markov

/-- The experiment `ρ(h; σ)` chosen at a history: the posterior marginal of the stage law. -/
noncomputable def Contract.experiment {E : Env Θ A S} {μ₀ : Belief Θ} (c : Contract E μ₀)
    (n : ℕ) (h : Hist Θ A S n) : Measure (Belief Θ) :=
  (c.stage n h).map Prod.fst

/-- A Receiver behaviour strategy: at every history, after seeing the posterior and the
recommendation, a Borel mixed action. This is the set `Σ_R` of all Receiver strategies. -/
structure RStrategy (Θ A S : Type*) [MeasurableSpace Θ] [MeasurableSpace A] [MeasurableSpace S]
    where
  act : (n : ℕ) → Kernel (Hist Θ A S n × (Belief Θ × A)) A
  markov : ∀ n, IsMarkovKernel (act n)

attribute [instance] RStrategy.markov

/-- The obedient Receiver strategy: take the recommended action. -/
noncomputable def RStrategy.obey : RStrategy Θ A S where
  act _ := Kernel.deterministic (fun x => x.2.2) (measurable_snd.comp measurable_snd)
  markov _ := inferInstance

/-- A penal code: the posterior law Sender induces at off-path histories (transfers are
always zero off path). -/
structure PenalCode (Θ A S : Type*) [MeasurableSpace Θ] [MeasurableSpace A] [MeasurableSpace S]
    where
  exper : (n : ℕ) → Kernel (Hist Θ A S n) (Belief Θ)
  markov : ∀ n, IsMarkovKernel (exper n)

attribute [instance] PenalCode.markov

/-- The penal code of §2 (p. 9): no information after a deviation (the posterior equals the
current prior). -/
noncomputable def Env.noInfoPenal (E : Env Θ A S) (μ₀ : Belief Θ) : PenalCode Θ A S where
  exper n := Kernel.deterministic (E.priorAt μ₀ n) (E.measurable_priorAt μ₀ n)
  markov _ := inferInstance

/-! ## The law of play (Ionescu–Tulcea) -/

section Play

variable [Nonempty A] [MeasurableEq A] {E : Env Θ A S} {μ₀ : Belief Θ}

/-- A fixed action used as the (irrelevant) recommendation off path and in the dummy record. -/
noncomputable def defaultAction (A : Type*) [Nonempty A] : A := Classical.arbitrary A

open Classical in
/-- One period of play at a history: on path Sender draws `(μ, a)` from the contract;
off path the penal code draws `μ`. Receiver then draws an action from `σR`, the public signal
is drawn from `Ŝ` integrated against `μ`, and a fresh public uniform draw is made. -/
noncomputable def stepKernel (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (n : ℕ) : Kernel (Hist Θ A S n) (Rec Θ A S) :=
  let K1 : Kernel (Hist Θ A S n) (Belief Θ × A) :=
    Kernel.piecewise (measurableSet_deviated n)
      ((pen.exper n).map fun μ => (μ, defaultAction A)) (c.stage n)
  let K2 := K1 ⊗ₖ σR.act n
  let K3 := K2 ⊗ₖ (E.signalKernel.comap (fun x : Hist Θ A S n × ((Belief Θ × A) × A) => x.2.1.1)
    (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  let K4 := K3 ×ₖ Kernel.const (Hist Θ A S n) (volume : Measure unitInterval)
  K4.map fun x => (x.1.1.1.1, x.1.1.1.2, x.1.1.2, x.1.2, x.2)

instance (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) (n : ℕ) :
    IsMarkovKernel (stepKernel c pen σR n) := by
  unfold stepKernel
  have h1 : IsMarkovKernel ((pen.exper n).map fun μ => (μ, defaultAction A)) :=
    Kernel.IsMarkovKernel.map _ (measurable_id.prodMk measurable_const)
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- The law of the period-0 coordinate: a dummy record carrying the period-0 public draw. -/
noncomputable def initLaw (E : Env Θ A S) (μ₀ : Belief Θ) : Measure (Rec Θ A S) :=
  ((E.signalKernel μ₀).prod (volume : Measure unitInterval)).map
    fun p => (μ₀, defaultAction A, defaultAction A, p.1, p.2)

/-- The law `P` of trajectories when Sender follows `c`, the penal code `pen` is used off path
and Receiver follows `σR`. -/
noncomputable def pathLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S) :
    Measure (Path Θ A S) :=
  Kernel.trajMeasure (initLaw E μ₀) (stepKernel c pen σR)

/-- The law of the continuation trajectory from a period-`τ` history. -/
noncomputable def contLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (τ : ℕ) (h : Hist Θ A S τ) : Measure (Path Θ A S) :=
  Kernel.traj (stepKernel c pen σR) τ h

/-- `P_σ` projected on period-`τ` histories (footnote 15), Receiver obeying. -/
noncomputable def histLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (τ : ℕ) :
    Measure (Hist Θ A S τ) :=
  (pathLaw c pen RStrategy.obey).map (Preorder.frestrictLe τ)

/-! ## Payoffs (normalized discounted, p. 9) -/

open Classical in
/-- The transfer actually paid in period `n` after history `h` and record `r`: the contract's
transfer if no deviation has occurred and Receiver obeys, and `0` otherwise (footnote 14). -/
noncomputable def paidTransfer (c : Contract E μ₀) (n : ℕ) (h : Hist Θ A S n)
    (r : Rec Θ A S) : ℝ :=
  if Deviated h ∨ r.recAct ≠ r.act then 0 else c.transfer n (h, r.post, r.recAct)

/-- Receiver's period-`n` payoff along a trajectory: `E_μ[u(b, θ)] + t`. -/
noncomputable def receiverFlow (c : Contract E μ₀) (n : ℕ) (x : Path Θ A S) : ℝ :=
  E.expU (x.rec n).post (x.rec n).act + paidTransfer c n (x.hist n) (x.rec n)

/-- Sender's period-`n` payoff along a trajectory: `E_μ[v(b, θ)] - k t`. -/
noncomputable def senderFlow (c : Contract E μ₀) (n : ℕ) (x : Path Θ A S) : ℝ :=
  E.expV (x.rec n).post (x.rec n).act - E.k * paidTransfer c n (x.hist n) (x.rec n)

/-- The transfer paid in period `n` along a trajectory. -/
noncomputable def transferFlow (c : Contract E μ₀) (n : ℕ) (x : Path Θ A S) : ℝ :=
  paidTransfer c n (x.hist n) (x.rec n)

/-- Normalized discounted value from period `τ` on: `(1-δ) Σ_{j≥0} δ^j E_P[f_{τ+j}]`. -/
noncomputable def discounted (δ : ℝ) (P : Measure (Path Θ A S)) (f : ℕ → Path Θ A S → ℝ)
    (τ : ℕ) : ℝ :=
  (1 - δ) * ∑' j : ℕ, δ ^ j * ∫ x, f (τ + j) x ∂P

/-- Receiver's continuation payoff `U(h_τ | σ_S, σ_R)`. -/
noncomputable def recValueAt (c : Contract E μ₀) (pen : PenalCode Θ A S) (σR : RStrategy Θ A S)
    (τ : ℕ) (h : Hist Θ A S τ) : ℝ :=
  discounted E.δ (contLaw c pen σR τ h) (receiverFlow c) τ

/-- Sender's continuation payoff `V(h_τ | σ)` (Receiver obeying). -/
noncomputable def senValueAt (c : Contract E μ₀) (pen : PenalCode Θ A S) (τ : ℕ)
    (h : Hist Θ A S τ) : ℝ :=
  discounted E.δ (contLaw c pen RStrategy.obey τ h) (senderFlow c) τ

/-- Normalized expected transfers from a history, `T(h_τ | σ)`. -/
noncomputable def transferValueAt (c : Contract E μ₀) (pen : PenalCode Θ A S) (τ : ℕ)
    (h : Hist Θ A S τ) : ℝ :=
  discounted E.δ (contLaw c pen RStrategy.obey τ h) (transferFlow c) τ

/-- Receiver's ex-ante payoff `U(σ)`. -/
noncomputable def recValue (c : Contract E μ₀) (pen : PenalCode Θ A S) : ℝ :=
  discounted E.δ (pathLaw c pen RStrategy.obey) (receiverFlow c) 0

/-- Sender's ex-ante payoff `V(σ)`. -/
noncomputable def senValue (c : Contract E μ₀) (pen : PenalCode Θ A S) : ℝ :=
  discounted E.δ (pathLaw c pen RStrategy.obey) (senderFlow c) 0

/-- Expected discounted transfers `T(σ) = (1-δ) E_σ[Σ_τ δ^τ t_τ]` (p. 37). -/
noncomputable def transferValue (c : Contract E μ₀) (pen : PenalCode Θ A S) : ℝ :=
  discounted E.δ (pathLaw c pen RStrategy.obey) (transferFlow c) 0

/-! ## Obedience and optimality (p. 9) -/

/-- Obedience: for every `τ` and `P_σ`-almost every `h_τ`, obeying is optimal among all
Receiver continuation strategies. -/
def Obedient (c : Contract E μ₀) (pen : PenalCode Θ A S) : Prop :=
  ∀ τ, ∀ᵐ h ∂histLaw c pen τ, ∀ σR : RStrategy Θ A S,
    recValueAt c pen σR τ h ≤ recValueAt c pen RStrategy.obey τ h

/-- Obedience of the continuation from a history `h_τ`: at every later period and almost every
on-path successor, obeying is optimal among all Receiver continuation strategies. -/
def ObedientFrom (c : Contract E μ₀) (pen : PenalCode Θ A S) (τ : ℕ) (h : Hist Θ A S τ) :
    Prop :=
  ∀ ς, τ ≤ ς → ∀ᵐ x ∂contLaw c pen RStrategy.obey τ h, ∀ σR : RStrategy Θ A S,
    recValueAt c pen σR ς (x.hist ς) ≤ recValueAt c pen RStrategy.obey ς (x.hist ς)

/-- Optimality within a class of feasible contracts for a given penal code: feasible, obedient,
and attaining the maximum of Sender's payoff among all feasible obedient contracts. -/
def OptimalAmong (Feas : Contract E μ₀ → Prop) (pen : PenalCode Θ A S) (c : Contract E μ₀) :
    Prop :=
  Feas c ∧ Obedient c pen ∧
    ∀ c' : Contract E μ₀, Feas c' → Obedient c' pen → senValue c' pen ≤ senValue c pen

/-- An optimal contract (p. 9): obedient and maximizing Sender's payoff among all obedient
contracts, deviations being punished with no information and no transfers. -/
def Optimal (c : Contract E μ₀) : Prop :=
  OptimalAmong (fun _ => True) (E.noInfoPenal μ₀) c

/-- `V*(μ₀, δ)`: Sender's payoff at the optimum, the supremum of `V(σ)` over obedient
contracts (the supremum is over a nonempty set bounded above by `sup |v|`). -/
noncomputable def Vstar (E : Env Θ A S) (μ₀ : Belief Θ) : ℝ :=
  sSup {w | ∃ c : Contract E μ₀, Obedient c (E.noInfoPenal μ₀) ∧ senValue c (E.noInfoPenal μ₀) = w}

/-- Definition 1 (p. 10): transfers are a last resort at `σ` if, for every `τ` and almost every
on-path recommendation `(μ, a)` at almost every `h_τ`, a positive transfer `t(h_τ)(μ, a) > 0`
implies that the experiment `ρ(h_ς)` reveals the state at almost every on-path successor
`h_ς ≿ {h_τ, μ, a}`, for every later period `ς > τ`. -/
def TransfersLastResort (c : Contract E μ₀) : Prop :=
  ∀ τ ς, τ < ς → ∀ᵐ x ∂pathLaw c (E.noInfoPenal μ₀) RStrategy.obey,
    0 < transferFlow c τ x → FullyReveals (c.experiment ς (x.hist ς))

/-! ## Outcome laws and interim obedience constraints -/

/-- The kernel from a record to the joint law of (state, action): `θ ∼ μ`, action `b`. -/
noncomputable def outcomeKernel : Kernel (Rec Θ A S) (Θ × A) :=
  (beliefKernel Θ).comap (fun r : Rec Θ A S => r.post) measurable_fst ×ₖ
    Kernel.deterministic (fun r : Rec Θ A S => r.act) (measurable_fst.comp (measurable_snd.comp
      measurable_snd))

/-- `Q^σ_ς`: the joint law of `(θ_ς, a_ς)` under `σ`. -/
noncomputable def outcomeLaw (c : Contract E μ₀) (pen : PenalCode Θ A S) (ς : ℕ) :
    Measure (Θ × A) :=
  outcomeKernel ∘ₘ (pathLaw c pen RStrategy.obey).map (fun x => x.rec ς)

/-- `Q^σ_ς(· | h_τ)`: the joint law of `(θ_ς, a_ς)` under `σ` starting from `h_τ`. -/
noncomputable def outcomeLawFrom (c : Contract E μ₀) (pen : PenalCode Θ A S) (τ : ℕ)
    (h : Hist Θ A S τ) (ς : ℕ) : Measure (Θ × A) :=
  outcomeKernel ∘ₘ (contLaw c pen RStrategy.obey τ h).map (fun x => x.rec ς)

/-- Receiver's payoff from obeying the recommendation `(μ, a)` at `h_τ` (left side of (IC)):
today's payoff and transfer, plus the expected continuation over `ŝ` and the next public draw. -/
noncomputable def obeyValue (c : Contract E μ₀) (pen : PenalCode Θ A S) (τ : ℕ)
    (h : Hist Θ A S τ) (μ : Belief Θ) (a : A) : ℝ :=
  (1 - E.δ) * (E.expU μ a + c.transfer τ (h, μ, a)) +
    E.δ * ∫ z, recValueAt c pen RStrategy.obey (τ + 1) (h.append (μ, a, a, z.1, z.2))
      ∂((E.signalKernel μ).prod (volume : Measure unitInterval))

/-- Receiver's best payoff from disobeying at posterior `μ` under the no-information,
no-transfer penal code (right side of (IC)). -/
noncomputable def deviationValue (E : Env Θ A S) (μ : Belief Θ) : ℝ :=
  (1 - E.δ) * E.staticValue μ +
    E.δ * ∫ s, E.noInfoValue (E.nextPrior (E.bayes μ s)) ∂(E.signalKernel μ)

end Play

end PayPersuade


