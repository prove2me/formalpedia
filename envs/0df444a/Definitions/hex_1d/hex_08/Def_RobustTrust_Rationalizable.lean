-- Prove2me | Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
-- name    : RobustTrust_Rationalizable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:25.052201+00:00
-- url     : https://prove2.me/theorems/1d08bd2c-cc6b-5531-ad44-0d83f06274d7
-- title:
--   Message law, versions of the interim belief P_β(·|m), robust rationalizability (Definition 2) and trust region equilibrium
-- statement:
--   For a reporting strategy $\beta$ the message law is $q=\alpha\tau+(1-\alpha)\int\beta(\cdot\mid s)\tau(ds)$. A measurable $p:\Delta(\Omega)\to\Delta(\Omega)$ is a version of the interim belief $P_\beta(\cdot\mid m)$ if $\int_A p(m)(\omega)\,q(dm)=\nu_\omega(A)=\alpha\int_A s(\omega)\tau(ds)+(1-\alpha)\int s(\omega)\beta(A\mid s)\tau(ds)$ for every $\omega$ and measurable $A$. $\sigma^*$ is *robustly rationalizable* if some $\beta^*$ with $\beta^*(M\mid s)=1$ for $s\in M$ is adversarial against $\sigma^*$ and some version $p$ of the posterior makes $\hat\sigma^*(m)$ Bayes-optimal at $p(m)$ for every $m\in M$. $(\sigma^*,\beta^*)$ is a *trust region equilibrium* if $\sigma^*$ is a TRS that is robustly rationalizable against $\beta^*$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Definition 2, p. 18 (PDF 19); Section 3.4, p. 21 (PDF 22); Appendix A.3, p. 52 (PDF 53)

import Mathlib
import Definitions.hex_da.hex_6e.Def_RobustTrust_TrustRegion

open MeasureTheory ProbabilityTheory

namespace RobustTrust

variable {Ω : Type} [Fintype Ω]

/-- The unconditional distribution of messages `q = α τ + (1 − α) ∫ β(· | s) τ(ds)` when the
misaligned adviser uses `β` (arXiv:2602.09490v3, Appendix A.3, p. 52 (PDF 53)). -/
noncomputable def msgLaw (τ : Measure (Belief Ω)) (α : ℝ) (β : ReportStrat Ω) :
    Measure (Belief Ω) :=
  ENNReal.ofReal α • τ + ENNReal.ofReal (1 - α) • τ.bind β.1

/-- `p` is a version of the agent's interim belief `P_β(· | m)` (arXiv:2602.09490v3, Section 3.4,
p. 18 (PDF 19), made precise in Appendix A.3, p. 52 (PDF 53)): `p` is measurable and, for every
state `ω`, `m ↦ p(m)(ω)` is a Radon–Nikodym derivative `dν_ω / dq` of
`ν_ω(A) = α ∫_A s(ω) τ(ds) + (1 − α) ∫ s(ω) β(A | s) τ(ds)` with respect to the message law
`q = msgLaw τ α β`; i.e. `∫_A p(m)(ω) q(dm) = ν_ω(A)` for every measurable `A`. Bayes' rule
determines `p` only `q`-almost everywhere. -/
def IsPosterior (τ : Measure (Belief Ω)) (α : ℝ) (β : ReportStrat Ω)
    (p : Belief Ω → Belief Ω) : Prop :=
  Measurable p ∧ ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
    ∫ m in A, (p m).1 ω ∂(msgLaw τ α β) =
      α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ

/-- The robust-rationalizability conditions for `σ` with witness `(β, p)`
(arXiv:2602.09490v3, Definition 2, p. 18 (PDF 19)): `β : M → ∆(M)` sends only messages in
`M = supp τ`, `β` is adversarial against `σ` (among all reporting strategies, which may send any
message), `p` is a version of the interim belief `P_β(· | m)`, and for every `m ∈ M`, `σ̂(m)` is
Bayes-optimal at `p(m)`.

**Formalization Note.** Since `P_β(· | m)` is only defined `q`-almost surely, Definition 2 is
read as in its proof (Appendix A.3, pp. 52–53): some version of the posterior rationalizes
`σ̂(m)` at every `m ∈ M`. -/
def IsRRWith (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ) (σ : AgentStrat D)
    (β : ReportStrat Ω) (p : Belief Ω → Belief Ω) : Prop :=
  (∀ s ∈ adviserSupport τ, β.1 s (adviserSupport τ)ᶜ = 0) ∧ IsAdversarial D τ α σ β ∧
    IsPosterior τ α β p ∧ ∀ m ∈ adviserSupport τ, IsBayesOptimal D (p m) (privAt D σ m)

/-- Robustly rationalizable strategy (arXiv:2602.09490v3, Definition 2, p. 18 (PDF 19)): there
is an adversarial strategy `β* : M → ∆(M)` against `σ*` such that, for all `m ∈ M`, `σ̂*(m)` is
Bayes-optimal at the interim belief `P_{β*}(· | m)`. -/
def IsRR (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ) (σ : AgentStrat D) : Prop :=
  ∃ (β : ReportStrat Ω) (p : Belief Ω → Belief Ω), IsRRWith D τ α σ β p

/-- Trust region equilibrium (arXiv:2602.09490v3, Section 3.4, p. 21 (PDF 22)): `(σ*, β*)` is a
TRE if `σ*` is a TRS (with trust region `T` and projection `P`) that is robustly rationalizable
against the adversarial strategy `β*`. -/
def IsTRE (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (α : ℝ) (σ : AgentStrat D)
    (β : ReportStrat Ω) (T : Set (Belief Ω)) (P : Belief Ω → Belief Ω) : Prop :=
  IsTRS D σ T P ∧ ∃ p : Belief Ω → Belief Ω, IsRRWith D τ α σ β p

end RobustTrust


