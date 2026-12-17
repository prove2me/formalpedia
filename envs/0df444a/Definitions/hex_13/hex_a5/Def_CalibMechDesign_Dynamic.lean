-- Prove2me | Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
-- name    : CalibMechDesign_Dynamic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:09.532145+00:00
-- url     : https://prove2.me/theorems/13a5b09a-04dd-5a40-92db-06785e607b42
-- title:
--   Repeated and dynamic mechanisms: play laws, limit-of-means best response, occupation measures, Definitions 5–8
-- statement:
--   Section 5 and Appendices C.1, C.2, D.3.1. A state $s$ ($\omega$, or $\tilde\omega=(\omega,\varepsilon)$) is drawn once; each period the agent's type is drawn i.i.d. from $f\in\Delta(\Theta)$, independent of the state; she participates with probability $p_t$ and, if she does, sends a message from $\sigma_t$ (functions of her history of types, messages or non-participation, and allocations); the mechanism $\varphi_t$ draws the allocation from the state, the public history and the message; non-participation yields $a_\varnothing$.
--
--   1. **Play law** $P^T$ of the state and the first $T$ periods (recursion (C.2), D.3.1), **$E[U_T]$** with $U_T=\frac1T\sum_{t<T}u(a_t,\theta_t,s)$, **best response** (13)/(D.8): $\liminf_T E_\sigma[U_T]\ge\limsup_T E_{\sigma'}[U_T]$ for every strategy $\sigma'$, **occupation measures** $\nu^T$ on $A\times\Theta\times S$ and on $A\times\Theta\times M\times S$ (Eq. 14).
--   2. **Repeated mechanism** (Section 5.1): $\varphi:M\times\Omega\times E\to\Delta(A)$, $M,E$ finite, $\eta\in\Delta(E)$, $\varphi(m_\varnothing,\cdot)=\delta_{a_\varnothing}$; strategies have no separate participation decision. **Definition 5**: $\vartheta$ is implementable if some repeated mechanism has a best response whose occupation measures converge to $\nu_\sigma$ with $\vartheta(a,\theta,\omega)=\sum_{\varepsilon,m}\nu_\sigma(a,\theta,m,\omega,\varepsilon)$. The partition cell $P(\tilde\omega)$ and $U(\tau_\varphi)$ (C.21).
--   3. **Dynamic mechanism** (Section 5.2): direct, $\varphi_t:\Omega\times(\Theta A_\varnothing)^{t-1}\times\Theta\to\Delta(A)$; it implements $\vartheta$ if a best response exists and the occupation measure on $A\times\Theta\times\Omega$ converges to $\vartheta$; full participation (implements $a_\varnothing$ after any non-participation); the truthful strategy.
--   4. **Definitions 6–8**: undetectable deviations $\sum_\theta f(\theta)\sigma(\theta'\mid\theta)=f(\theta')$, lack of profitable undetectable deviations, ex ante individual rationality (for a payoff $v:A\times\Theta\to\mathbb R$; at a belief $\mu$, $v(a,\theta)=\sum_\omega\mu(\omega)u(a,\theta,\omega)$); IC and IR at a belief for types independent of the state.
--
--   **Formalization Note** The finite-horizon laws $P^T$ are the finite-dimensional distributions of the Ionescu-Tulcea measure (C.3); $E[U_T]$ and $\nu^T$ depend only on them. Mechanisms and reporting strategies are Markov kernels, so the general (standard Borel) message space of Appendix D.3.1 is covered. On finite sets weak* convergence of occupation measures is pointwise convergence. Periods are indexed from $0$.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Section 5 (pp. 26–32, PDF 27–33), Appendices C.1–C.2 and D.3.1

import Mathlib
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

/-!
# Repeated and dynamic mechanisms with a limit-of-means agent

Doval and Smolin, *Calibrated Mechanism Design*, arXiv:2512.17858v2, Section 5 (pp. 26–32,
PDF 27–33: repeated mechanisms, best response (13), occupation measure (14), Definition 5,
dynamic mechanisms, Definitions 6–8), Appendix C.1–C.2 (PDF 42–43, 49–50) and Appendix D.3.1
(pp. 68–69, PDF 69–70).

**Formalization Note.**
* One framework covers all three games. A *state* `s` (the state `ω`, or `ω̃ = (ω,ε)` for a
  repeated mechanism) is drawn once from `ρ`; each period the agent's type is drawn i.i.d. from
  `f ∈ Δ(Θ)`, independent of the state; the agent participates with probability `p_t` and, if she
  does, sends a message drawn from `σ_t`; the mechanism draws the allocation from
  `ϕ_t(s, public history, message)`; after non-participation the allocation is `a∅`.
  The agent's history records types, messages (`Sum.inl m`) or non-participation (`Sum.inr ()`,
  the paper's `∅`), and allocations; the mechanism's public history omits the types.
  This is (C.2) and the recursion of Appendix D.3.1 (PDF 70). Periods are indexed by `ℕ` from `0`
  (the paper's period `t+1`), and histories before period `t` are `Fin t → Θ × (M ⊕ Unit) × A`.
* The law of play up to period `T` is the measure `law T` on `S × (Fin T → Θ × (M ⊕ Unit) × A)`
  built recursively by `Measure.bind`; these are the finite-dimensional distributions `P^T` of
  (C.1)–(C.3), which determine the Ionescu-Tulcea measure on infinite histories. Every
  expectation the paper uses (`E[U_T]`, the occupation measures `ν^T`) depends on `P^T` only.
  The mechanism and the reporting strategy are Markov kernels and `p_t` is measurable, so every
  map passed to `Measure.bind`/`Measure.map` is measurable.
* `U_T = (1/T) Σ_{t<T} u(a_t, θ_t, s)`; best response is (13)/(D.8):
  `liminf_T E_σ[U_T] ≥ limsup_T E_{σ'}[U_T]` for every strategy `σ'`. The sequences are bounded
  (finite `A`, `Θ`, state space), so the real `liminf`/`limsup` are the usual ones.
* Occupation measures are the finite vectors `ν^T(a,θ,s)` (or `ν^T(a,θ,m,s)`); on finite sets
  weak* convergence is pointwise convergence.
* A repeated mechanism is `φ : M × Ω × E → Δ(A)` with `M`, `E` finite, `η ∈ Δ(E)`, and a message
  `m∅` with `φ(m∅,·) = δ_{a∅}`; the agent has no separate participation decision, so its
  strategies are those with `p_t ≡ 1`.
* A dynamic mechanism (Section 5.2) is direct: messages are type reports, `M = Θ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace CalibMechDesign

section Framework

variable {S Θ M A : Type*} [MeasurableSpace S] [MeasurableSpace Θ] [MeasurableSpace M]
  [MeasurableSpace A] [Fintype Θ]

/-- One period of play from the agent's point of view: type, message or non-participation,
allocation. -/
abbrev Rec (Θ M A : Type*) := Θ × (M ⊕ Unit) × A

/-- A (general, possibly indirect) dynamic mechanism: `ϕ_t : S × (M A∅)^t × M → Δ(A)`
(Appendix D.3.1). -/
structure DynMech (S M A : Type*) [MeasurableSpace S] [MeasurableSpace M] [MeasurableSpace A] where
  κ : (t : ℕ) → Kernel (S × (Fin t → (M ⊕ Unit) × A) × M) A

/-- Each `ϕ_t` is a Markov kernel. -/
def DynMech.IsMarkov (ϕ : DynMech S M A) : Prop := ∀ t, IsMarkovKernel (ϕ.κ t)

/-- A behavioral strategy of the agent: participation probabilities `p_t : H^t × Θ → [0,1]` and
reporting kernels `σ_t : H^t × Θ → Δ(M)`. -/
structure AgentStrategy (Θ M A : Type*) [MeasurableSpace Θ] [MeasurableSpace M]
    [MeasurableSpace A] where
  p : (t : ℕ) → (Fin t → Rec Θ M A) × Θ → ℝ
  σ : (t : ℕ) → Kernel ((Fin t → Rec Θ M A) × Θ) M

/-- Admissibility of a strategy: `p_t` measurable with values in `[0,1]`, `σ_t` Markov. -/
def AgentStrategy.IsValid (st : AgentStrategy Θ M A) : Prop :=
  ∀ t, Measurable (st.p t) ∧ (∀ x, st.p t x ∈ Set.Icc (0 : ℝ) 1) ∧ IsMarkovKernel (st.σ t)

/-- The mechanism's view of the history: messages (or `∅`) and allocations. -/
def pubHist {t : ℕ} (h : Fin t → Rec Θ M A) : Fin t → (M ⊕ Unit) × A := fun s => (h s).2

/-- The law of period `t`'s record given the state and the history (C.2, D.3.1). -/
noncomputable def stepLaw (f : Θ → ℝ) (a0 : A) (ϕ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (x : S × (Fin t → Rec Θ M A)) : Measure (Rec Θ M A) :=
  ∑ θ : Θ, ENNReal.ofReal (f θ) •
    (ENNReal.ofReal (st.p t (x.2, θ)) •
        (st.σ t (x.2, θ)).bind
          (fun m => (ϕ.κ t (x.1, pubHist x.2, m)).map (fun a => (θ, (Sum.inl m : M ⊕ Unit), a))) +
      ENNReal.ofReal (1 - st.p t (x.2, θ)) • Measure.dirac (θ, (Sum.inr () : M ⊕ Unit), a0))

/-- The law `P^T` of the state and the first `T` periods of play. -/
noncomputable def playLaw (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (ϕ : DynMech S M A)
    (st : AgentStrategy Θ M A) : (T : ℕ) → Measure (S × (Fin T → Rec Θ M A))
  | 0 => ρ.map (fun s => (s, fun i => Fin.elim0 i))
  | T + 1 => (playLaw ρ f a0 ϕ st T).bind
      (fun x => (stepLaw f a0 ϕ st T x).map (fun r => (x.1, Fin.snoc x.2 r)))

/-- `E[U_T]`, the expected average payoff through period `T`, `U_T = (1/T) Σ_t u(a_t,θ_t,s)`. -/
noncomputable def avgPayoff (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (u : A → Θ → S → ℝ)
    (ϕ : DynMech S M A) (st : AgentStrategy Θ M A) (T : ℕ) : ℝ :=
  ∫ x, (1 / (T : ℝ)) * ∑ t : Fin T, u (x.2 t).2.2 (x.2 t).1 x.1 ∂(playLaw ρ f a0 ϕ st T)

/-- `st` is a best response among the strategies satisfying `adm` (Equation 13 / D.8):
`liminf_T E_st[U_T] ≥ limsup_T E_st'[U_T]` for every admissible `st'`. -/
def IsBestResponseAmong (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (u : A → Θ → S → ℝ)
    (ϕ : DynMech S M A) (adm : AgentStrategy Θ M A → Prop) (st : AgentStrategy Θ M A) : Prop :=
  adm st ∧ ∀ st', adm st' →
    limsup (fun T => avgPayoff ρ f a0 u ϕ st' T) atTop ≤
      liminf (fun T => avgPayoff ρ f a0 u ϕ st T) atTop

/-- Best response among all valid behavioral strategies (D.8). -/
def IsBestResponse (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (u : A → Θ → S → ℝ)
    (ϕ : DynMech S M A) (st : AgentStrategy Θ M A) : Prop :=
  IsBestResponseAmong ρ f a0 u ϕ AgentStrategy.IsValid st

/-- The occupation measure through period `T` on `A × Θ × S` (true types, realized allocations,
`a∅` after non-participation): `ν^T(a,θ,s) = (1/T) Σ_t P(a_t = a, θ_t = θ, state = s)`. -/
noncomputable def occupation (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (ϕ : DynMech S M A)
    (st : AgentStrategy Θ M A) (T : ℕ) (a : A) (θ : Θ) (s : S) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T,
    (playLaw ρ f a0 ϕ st T {x | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a}).toReal

/-- The occupation measure through period `T` on `A × Θ × M × S` (Equation 14). -/
noncomputable def occupationMsg (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (ϕ : DynMech S M A)
    (st : AgentStrategy Θ M A) (T : ℕ) (a : A) (θ : Θ) (m : M) (s : S) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T,
    (playLaw ρ f a0 ϕ st T {x | x.1 = s ∧ x.2 t = (θ, Sum.inl m, a)}).toReal

/-- The marginal of a history on states, types and allocations, `Ω × (Θ × A)^T`. -/
def outcomePath {T : ℕ} (x : S × (Fin T → Rec Θ M A)) : S × (Fin T → Θ × A) :=
  (x.1, fun t => ((x.2 t).1, (x.2 t).2.2))

end Framework

/-! ### Repeated mechanisms (Section 5.1) -/

section Repeated

variable {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
  [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace M] [MeasurableSpace A]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass E] [MeasurableSingletonClass M]

/-- A repeated mechanism `φ : M × Ω × E → Δ(A)` with device law `η ∈ Δ(E)` and a message `m∅`
that yields the outside option: `φ(m∅,ω,ε) = δ_{a∅}`. -/
def IsRepeatedMech [DecidableEq A] (a0 : A) (η : E → ℝ) (mnull : M) (φ : M → Ω × E → A → ℝ) :
    Prop :=
  η ∈ stdSimplex ℝ E ∧ (∀ m s, φ m s ∈ stdSimplex ℝ A) ∧
    ∀ s a, φ mnull s a = if a = a0 then 1 else 0

/-- The repeated mechanism as a (history-independent) dynamic mechanism on the state
`ω̃ = (ω,ε)`. -/
noncomputable def repeatedAsDyn (φ : M → Ω × E → A → ℝ) : DynMech (Ω × E) M A where
  κ := fun _ => Kernel.comap
    (Kernel.ofFunOfCountable (fun y : (Ω × E) × M =>
      ∑ a, ENNReal.ofReal (φ y.2 y.1 a) • Measure.dirac a))
    (fun x => (x.1, x.2.2)) (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

/-- The prior `µ0 ⊗ η` on `Ω̃ = Ω × E`. -/
noncomputable def priorTilde (μ0 : Ω → ℝ) (η : E → ℝ) : Measure (Ω × E) :=
  ∑ s : Ω × E, ENNReal.ofReal (μ0 s.1 * η s.2) • Measure.dirac s

/-- Strategies in a repeated mechanism: valid and without a separate participation decision. -/
def IsRepStrategy {Θ : Type*} [MeasurableSpace Θ] (st : AgentStrategy Θ M A) : Prop :=
  st.IsValid ∧ ∀ t x, st.p t x = 1

/-- Implementation by a repeated mechanism (Definition 5): some repeated mechanism with finite
message and device spaces has a best response `σ` whose occupation measures converge to `ν_σ`, and
`ϑ(a,θ,ω) = Σ_{ε,m} ν_σ(a,θ,m,ω,ε)`. -/
def RepImplementable {Θ : Type*} [Fintype Θ] [MeasurableSpace Θ] [DecidableEq A]
    (μ0 : Ω → ℝ) (f : Θ → ℝ) (u : A → Θ → Ω → ℝ) (a0 : A) (ϑ : A → Θ → Ω → ℝ) : Prop :=
  ∃ (nM nE : ℕ) (η : Fin nE → ℝ) (mnull : Fin nM) (φ : Fin nM → Ω × Fin nE → A → ℝ)
    (st : AgentStrategy Θ (Fin nM) A) (ν : A → Θ → Fin nM → Ω × Fin nE → ℝ),
    IsRepeatedMech a0 η mnull φ ∧
    IsBestResponseAmong (priorTilde μ0 η) f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ)
      IsRepStrategy st ∧
    (∀ a θ m s, Tendsto (fun T => occupationMsg (priorTilde μ0 η) f a0 (repeatedAsDyn φ) st T
      a θ m s) atTop (𝓝 (ν a θ m s))) ∧
    ∀ a θ ω, ϑ a θ ω = ∑ e, ∑ m, ν a θ m (ω, e)

/-- The cell `P(ω̃)` of the partition of `Ω × E` induced by `φ`: the states at which `φ(·|·,ω̃)`
is the same map `M → Δ(A)` (the calibrated information structure `π_φ`). -/
noncomputable def cell [DecidableEq M] [DecidableEq A] [DecidableEq Ω] [DecidableEq E]
    (φ : M → Ω × E → A → ℝ) (s : Ω × E) : Finset (Ω × E) :=
  univ.filter (fun s' => ∀ m a, φ m s' a = φ m s a)

/-- `U(τ_φ)` (Equation C.21): the agent's payoff when she learns the calibrated information
structure `π_φ` and best responds: `E_{τ_φ}[Σ_θ f(θ) max_m Σ_ω̃ µ(ω̃) Σ_a φ(a|m,ω̃) u(a,θ,ω)]`,
where `τ_φ = Σ_ω̃ (µ0 ⊗ η)(ω̃) δ_{µ(·|P(ω̃))}`. -/
noncomputable def payoffCalibrated {Θ : Type*} [Fintype Θ] [DecidableEq M] [DecidableEq A]
    [DecidableEq Ω] [DecidableEq E] (μ0 : Ω → ℝ) (η : E → ℝ) (f : Θ → ℝ)
    (u : A → Θ → Ω → ℝ) (φ : M → Ω × E → A → ℝ) : ℝ :=
  ∑ s : Ω × E, μ0 s.1 * η s.2 * ∑ θ, f θ * ⨆ m : M,
    ∑ s' ∈ cell φ s, (μ0 s'.1 * η s'.2 / ∑ s'' ∈ cell φ s, μ0 s''.1 * η s''.2) *
      ∑ a, φ m s' a * u a θ s'.1

end Repeated

/-! ### Dynamic mechanisms (Section 5.2) and Definitions 6–8 -/

section DynamicDirect

variable {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]

/-- Definition 6: `σ : Θ → Δ(Θ)` is an undetectable deviation, `Σ_θ f(θ) σ(θ'|θ) = f(θ')`. -/
def IsUndetectable (f : Θ → ℝ) (σ : Θ → Θ → ℝ) : Prop :=
  (∀ θ, σ θ ∈ stdSimplex ℝ Θ) ∧ ∀ θ', ∑ θ, f θ * σ θ θ' = f θ'

/-- Definition 7 for a payoff `v : A × Θ → ℝ` (no state): `r : Θ → Δ(A)` lacks profitable
undetectable deviations. -/
def LacksPUD (f : Θ → ℝ) (v : A → Θ → ℝ) (r : Θ → A → ℝ) : Prop :=
  ∀ σ, IsUndetectable f σ →
    ∑ θ, f θ * ∑ θ', σ θ θ' * ∑ a, r θ' a * v a θ ≤ ∑ θ, f θ * ∑ a, r θ a * v a θ

/-- Definition 8 for a payoff `v : A × Θ → ℝ` (no state): ex ante individual rationality. -/
def ExAnteIR (f : Θ → ℝ) (v : A → Θ → ℝ) (a0 : A) (r : Θ → A → ℝ) : Prop :=
  ∑ θ, f θ * v a0 θ ≤ ∑ θ, f θ * ∑ a, r θ a * v a θ

/-- The agent's expected payoff at belief `µ`: `Σ_ω µ(ω) u(a,θ,ω)`. -/
def payoffAt (u : A → Θ → Ω → ℝ) (μ : Ω → ℝ) : A → Θ → ℝ :=
  fun a θ => ∑ ω, μ ω * u a θ ω

/-- IC of `r : Θ → Δ(A)` for an agent with belief `µ` (types independent of the state). -/
def ICBelief (u : A → Θ → Ω → ℝ) (μ : Ω → ℝ) (r : Θ → A → ℝ) : Prop :=
  ∀ θ θ', ∑ a, r θ' a * payoffAt u μ a θ ≤ ∑ a, r θ a * payoffAt u μ a θ

/-- IR of `r : Θ → Δ(A)` for an agent with belief `µ` (types independent of the state). -/
def IRBelief (u : A → Θ → Ω → ℝ) (a0 : A) (μ : Ω → ℝ) (r : Θ → A → ℝ) : Prop :=
  ∀ θ, payoffAt u μ a0 θ ≤ ∑ a, r θ a * payoffAt u μ a θ

variable [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace A]

/-- The prior as a measure on `Ω`. -/
noncomputable def priorMeasure (μ0 : Ω → ℝ) : Measure Ω :=
  ∑ ω, ENNReal.ofReal (μ0 ω) • Measure.dirac ω

/-- The truthful, always-participating strategy in a direct mechanism (`M = Θ`). -/
noncomputable def truthful : AgentStrategy Θ Θ A where
  p := fun _ _ => 1
  σ := fun _ => Kernel.deterministic (fun x => x.2) measurable_snd

/-- A direct dynamic mechanism (`M = Θ`) with the full-participation property: after any
non-participation it implements `a∅` (Appendix D.3.1, `ϕ̃`). -/
def IsFullParticipation [DecidableEq A] (a0 : A) (ϕ : DynMech Ω Θ A) : Prop :=
  ∀ t ω (h : Fin t → (Θ ⊕ Unit) × A) θ, (∃ s, (h s).1 = Sum.inr ()) →
    ϕ.κ t (ω, h, θ) = Measure.dirac a0

/-- Implementation by a dynamic mechanism (Section 5.2): the agent has a best response `(p,σ)`
and the occupation measure on `A × Θ × Ω` converges to `ϑ`. -/
def DynImplements (ρ : Measure Ω) (f : Θ → ℝ) (u : A → Θ → Ω → ℝ) (a0 : A) (ϕ : DynMech Ω Θ A)
    (ϑ : A → Θ → Ω → ℝ) : Prop :=
  ϕ.IsMarkov ∧ ∃ st : AgentStrategy Θ Θ A, IsBestResponse ρ f a0 u ϕ st ∧
    ∀ a θ ω, Tendsto (fun T => occupation ρ f a0 ϕ st T a θ ω) atTop (𝓝 (ϑ a θ ω))

end DynamicDirect

end CalibMechDesign


