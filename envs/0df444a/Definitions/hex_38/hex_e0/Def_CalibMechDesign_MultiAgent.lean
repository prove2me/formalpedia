-- Prove2me | Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent
-- name    : CalibMechDesign_MultiAgent
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:08.312998+00:00
-- url     : https://prove2.me/theorems/38e00eef-acb0-50f6-b442-7d15511af60d
-- title:
--   N-agent calibrated mechanisms, φfull, and generalized two-stage mechanisms
-- statement:
--   $N$ agents (a finite type $\iota$) with finite types $\Theta_i$ and allocations $A_i$; $f(\theta\mid\omega)=\prod_i f_i(\theta_i\mid\omega)$ (Eq. 1); $u_i:A_i\times\Theta_i\times\Omega\to\mathbb R$; outside option $a_\varnothing=(a_{i\varnothing})_i$.
--
--   1. **Interim allocation rule** (Eq. 3): $s^*_i(a_i\mid\theta_i)=E_{\theta_{-i}\sim f_{-i}(\cdot\mid\omega)}\big[\sum_{a_{-i}}r(\theta_i,\theta_{-i})(a_i,a_{-i})\big]$; the calibrated information structure is $\pi_{\varphi,i}(\omega,\varepsilon)$ = the interim rule of $\varphi(\cdot,\omega,\varepsilon)$.
--   2. **$M_{\rm cal}$** (Definition 2): for every agent there is a posterior map $T_i$ of her signal and, for almost every signal, each type $\theta_i$ (belief $\propto T_i(s)(\omega)f_i(\theta_i\mid\omega)$, footnote 41) prefers truthful reporting and participation.
--   3. **$\varphi_{\rm full}$** (p. 11): for every $(\omega,\varepsilon)$, $\varphi(\cdot,\omega,\varepsilon)$ is a designer-optimal direct mechanism among those that are interim IC and IR under $f_{-i}(\cdot\mid\omega)$ for every agent and type (common knowledge of $\omega$, PDF 39). **Private values**: $u_i$ does not depend on $\omega$.
--   4. **Generalized two-stage mechanism** (Definition 4): $\beta:\Omega\to\Delta(\Delta(\Omega)^N)$ with Bayes-plausible marginals, interim rules $\alpha_i:\Theta_i\times\Delta(\Omega)\to\Delta(A_i)$, an ex-post rule $\alpha:\Theta\times\Omega\times\Delta(\Omega)^N\to\Delta(A)$ satisfying the consistency condition 3, outcome $\vartheta(a,\theta,\omega)=\mu_0(\omega)f(\theta\mid\omega)\int\alpha(a\mid\theta,\omega,\mu)\beta(d\mu\mid\omega)$; IC and IR when each $\alpha_i(\cdot\mid\cdot,\mu_i)$ is IC and IR for agent $i$ holding $\mu_i$, for every belief profile in the support of $\mu_0\otimes\beta$.
--
--   **Formalization Note** As in the single-agent definitions, constraints given a signal hold for almost every signal and are multiplied by the normalizing constant. Bayes plausibility of $\beta$ is Bayes plausibility (consistency form) of every marginal $\beta_i$, the characterization of Arieli et al. quoted on PDF 18.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Section 2 (pp. 6–11, PDF 7–12), Definition 4 (p. 17, PDF 18), Appendices A–B

import Mathlib
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

/-!
# Calibrated mechanisms with `N` agents, `φfull`, and generalized two-stage mechanisms

Doval and Smolin, *Calibrated Mechanism Design*, arXiv:2512.17858v2, Section 2 (pp. 6–11,
PDF 7–12: primitives, Equation 1, Definition 1 (Equation 3), IC(θi,s*i), IR(θi,s*i),
Definition 2, `φfull`), Definition 4 (p. 17, PDF 18), Appendix A (PDF 38–39), Appendix B
(PDF 39–41).

**Formalization Note.**
* Agents are a finite type `ι`; agent `i` has finite types `Θ i` and allocations `A i`; type and
  allocation profiles are `∀ i, Θ i` and `∀ i, A i` (`A = ×_i A_i`). The type law is the product
  `f(θ|ω) = ∏_i f_i(θ_i|ω)` (Equation 1, `typeProb`). Agent `i`'s payoff is
  `u_i : A_i × Θ_i × Ω → ℝ`; the outside option is the profile `a∅`.
* The interim allocation rule of agent `i` (Equation 3) is
  `s*_i(a_i|θ_i) = E_{θ_{-i} ~ f_{-i}(·|ω)} [Σ_{a_{-i}} r(θ_i,θ_{-i})(a_i,a_{-i})]` (`interim`);
  the calibrated information structure is `π_{φ,i}(ω,ε) = interim of φ(·,ω,ε)` (`calibSignalN`).
* As in the single-agent file, conditioning on agent `i`'s signal uses a posterior map
  `T_i : S*_i → Δ(Ω)` (Appendix B, `T_i`); agent `i` of type `θ_i` holds the belief
  `∝ T_i(s)(ω) f_i(θ_i|ω)` (footnote 41); the constraints are required for almost every signal
  and are multiplied by the normalizing constant.
* `φfull(·,ω,ε)` is a designer-optimal direct mechanism among those that are IC and IR when it
  is common knowledge that the state is `ω`: interim Bayesian IC and IR under `f_{-i}(·|ω)` for
  every agent and every type, as in the proof of Theorem 1 (PDF 39).
* Generalized two-stage mechanisms (Definition 4): `β : Ω → Δ(Δ(Ω)^N)` is a family of
  probability measures on belief profiles `ι → Δ(Ω)`; Bayes plausibility of `β` is Bayes
  plausibility (consistency form) of each marginal `β_i` (the characterization of Arieli et al.
  quoted on PDF 18); "on the support of `µ0 ⊗ β`" is the topological support of
  `Σ_ω µ0(ω) β(·|ω)` in the product space `ι → Δ(Ω)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CalibMechDesign

/-- Primitives of the `N`-agent model (Section 2). -/
structure MAModel (ι Ω : Type*) (Θ A : ι → Type*) [Fintype Ω] [∀ i, Fintype (Θ i)] where
  μ0 : Ω → ℝ
  μ0_mem : μ0 ∈ stdSimplex ℝ Ω
  f : (i : ι) → Ω → Θ i → ℝ
  f_mem : ∀ i ω, f i ω ∈ stdSimplex ℝ (Θ i)
  u : (i : ι) → A i → Θ i → Ω → ℝ
  a0 : (i : ι) → A i

variable {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- `f(θ|ω) = ∏_i f_i(θ_i|ω)` (Equation 1). -/
def typeProb (M : MAModel ι Ω Θ A) (ω : Ω) (θ : ∀ i, Θ i) : ℝ := ∏ i, M.f i ω (θ i)

/-- `f_{-i}(θ_{-i}|ω) = ∏_{j ≠ i} f_j(θ_j|ω)`. -/
def othersProb (M : MAModel ι Ω Θ A) (i : ι) (ω : Ω) (θ : ∀ j, Θ j) : ℝ :=
  ∏ j ∈ univ.erase i, M.f j ω (θ j)

/-- Agent `i`'s interim allocation rule of the ex-post rule `r : Θ → Δ(A)` at state `ω`
(right-hand side of Equation 3). -/
def interim (M : MAModel ι Ω Θ A) (ω : Ω) (r : (∀ j, Θ j) → (∀ j, A j) → ℝ) (i : ι) :
    Θ i → A i → ℝ :=
  fun θi ai => ∑ θ : (∀ j, Θ j), if θ i = θi then
    othersProb M i ω θ * ∑ a : (∀ j, A j), (if a i = ai then r θ a else 0) else 0

/-- Agent `i`'s IC at belief `μ` for her interim rule `s : Θ_i → Δ(A_i)`; her belief given type
`θ_i` is `∝ μ(ω) f_i(θ_i|ω)`. -/
def ICAtI (M : MAModel ι Ω Θ A) (i : ι) (μ : Ω → ℝ) (s : Θ i → A i → ℝ) : Prop :=
  ∀ θi θi' : Θ i, ∑ ω, μ ω * M.f i ω θi * ∑ ai, s θi' ai * M.u i ai θi ω ≤
    ∑ ω, μ ω * M.f i ω θi * ∑ ai, s θi ai * M.u i ai θi ω

/-- Agent `i`'s IR at belief `μ` for her interim rule `s`. -/
def IRAtI (M : MAModel ι Ω Θ A) (i : ι) (μ : Ω → ℝ) (s : Θ i → A i → ℝ) : Prop :=
  ∀ θi : Θ i, ∑ ω, μ ω * M.f i ω θi * M.u i (M.a0 i) θi ω ≤
    ∑ ω, μ ω * M.f i ω θi * ∑ ai, s θi ai * M.u i ai θi ω

/-- A mechanism `φ : Θ × Ω × [0,1] → Δ(A)` (Equation 2), measurable in `ε`. -/
def IsMechanismN (φ : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ) : Prop :=
  (∀ θ ω ε, φ θ ω ε ∈ stdSimplex ℝ (∀ i, A i)) ∧ ∀ θ ω a, Measurable (fun ε => φ θ ω ε a)

/-- The calibrated information structure, agent `i`'s component: `π_{φ,i}(ω,ε)` (Equation 3). -/
def calibSignalN (M : MAModel ι Ω Θ A) (φ : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ)
    (i : ι) (ω : Ω) (ε : unitInterval) : Θ i → A i → ℝ :=
  interim M ω (fun θ a => φ θ ω ε a) i

/-- `φ ∈ M_cal` (Definition 2): every agent's IC(θi,s*i) and IR(θi,s*i) hold for almost every
signal of her calibrated information structure. -/
def CalibICIRN (M : MAModel ι Ω Θ A)
    (φ : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ) : Prop :=
  ∀ i : ι, ∃ T : (Θ i → A i → ℝ) → Belief Ω, IsPosteriorMap M.μ0 (calibSignalN M φ i) T ∧
    ∀ ω, 0 < M.μ0 ω → ∀ᵐ ε ∂(volume : Measure unitInterval),
      ICAtI M i ((T (calibSignalN M φ i ω ε) : Belief Ω) : Ω → ℝ) (calibSignalN M φ i ω ε) ∧
      IRAtI M i ((T (calibSignalN M φ i ω ε) : Belief Ω) : Ω → ℝ) (calibSignalN M φ i ω ε)

/-- The outcome distribution of `φ` under truthful full participation. -/
noncomputable def calibOutcomeN (M : MAModel ι Ω Θ A)
    (φ : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ) : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ :=
  fun a θ ω => M.μ0 ω * typeProb M ω θ * ∫ ε, φ θ ω ε a

/-- `ϑ` is implementable by an IC and IR calibrated mechanism (`N` agents). -/
def CalibImplementableN (M : MAModel ι Ω Θ A) (ϑ : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) : Prop :=
  ∃ φ, IsMechanismN φ ∧ CalibICIRN M φ ∧ ϑ = calibOutcomeN M φ

/-- The designer's expected payoff `E[w(φ(θ,ω,ε),θ,ω)]` (objective of `OPT_cal`). -/
noncomputable def calibValueN (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ)
    (φ : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ) : ℝ :=
  ∑ ω, M.μ0 ω * ∑ θ, typeProb M ω θ * ∫ ε, ∑ a, φ θ ω ε a * w a θ ω

/-! ### `φfull` (p. 11, PDF 12) -/

/-- A direct mechanism `d : Θ → Δ(A)` is IC and IR when it is common knowledge that the state is
`ω`: interim Bayesian IC and IR under `f_{-i}(·|ω)` for every agent and every type. -/
def CKICIR (M : MAModel ι Ω Θ A) (ω : Ω) (d : (∀ i, Θ i) → (∀ i, A i) → ℝ) : Prop :=
  (∀ θ, d θ ∈ stdSimplex ℝ (∀ i, A i)) ∧ ∀ i : ι, ∀ θi θi' : Θ i,
    ∑ ai, interim M ω d i θi' ai * M.u i ai θi ω ≤ ∑ ai, interim M ω d i θi ai * M.u i ai θi ω ∧
    M.u i (M.a0 i) θi ω ≤ ∑ ai, interim M ω d i θi ai * M.u i ai θi ω

/-- The designer's expected payoff from `d` when the state is `ω`. -/
def ckValue (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) (ω : Ω)
    (d : (∀ i, Θ i) → (∀ i, A i) → ℝ) : ℝ :=
  ∑ θ, typeProb M ω θ * ∑ a, d θ a * w a θ ω

/-- `d` is a designer-optimal IC and IR direct mechanism under common knowledge of `ω`. -/
def IsCKOptimal (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) (ω : Ω)
    (d : (∀ i, Θ i) → (∀ i, A i) → ℝ) : Prop :=
  CKICIR M ω d ∧ ∀ d', CKICIR M ω d' → ckValue M w ω d' ≤ ckValue M w ω d

/-- `φfull`: a mechanism such that for every `(ω,ε)`, `φfull(·,ω,ε)` is a designer-optimal IC
and IR direct mechanism when it is common knowledge that the state is `ω`. -/
def IsPhiFull (M : MAModel ι Ω Θ A) (w : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ)
    (φ : (∀ i, Θ i) → Ω → unitInterval → (∀ i, A i) → ℝ) : Prop :=
  IsMechanismN φ ∧ ∀ ω ε, IsCKOptimal M w ω (fun θ a => φ θ ω ε a)

/-- Private values: `u_i(a_i,θ_i,ω)` does not depend on `ω`. -/
def PrivateValues (M : MAModel ι Ω Θ A) : Prop :=
  ∀ i (ai : A i) (θi : Θ i) ω ω', M.u i ai θi ω = M.u i ai θi ω'

/-! ### Generalized two-stage mechanisms (Definition 4) -/

/-- The belief distribution `µ0 ⊗ β` on belief profiles. -/
noncomputable def beliefDistN (μ0 : Ω → ℝ) (β : Ω → Measure (ι → Belief Ω)) :
    Measure (ι → Belief Ω) :=
  ∑ ω, ENNReal.ofReal (μ0 ω) • β ω

/-- The data of an IC and IR generalized two-stage mechanism implementing `ϑ` (Definition 4,
items 1–3 and the IC/IR clause). -/
def IsICIRGenTwoStage (M : MAModel ι Ω Θ A) (β : Ω → Measure (ι → Belief Ω))
    (αi : (i : ι) → Θ i → Belief Ω → A i → ℝ)
    (αbar : (∀ i, Θ i) → Ω → (ι → Belief Ω) → (∀ i, A i) → ℝ) : Prop :=
  (∀ ω, IsProbabilityMeasure (β ω)) ∧
  -- item 2: `β` is Bayes plausible (each marginal, consistency form)
  (∀ i, BayesPlausible M.μ0 (fun ω => (β ω).map (fun μ => μ i))) ∧
  -- the interim and ex-post rules are measurable transition probabilities
  (∀ i θi μ, αi i θi μ ∈ stdSimplex ℝ (A i)) ∧ (∀ i θi ai, Measurable (fun μ => αi i θi μ ai)) ∧
  (∀ θ ω μ, αbar θ ω μ ∈ stdSimplex ℝ (∀ i, A i)) ∧
  (∀ θ ω a, Measurable (fun μ => αbar θ ω μ a)) ∧
  -- item 3: consistency of the interim rules with the ex-post rule
  (∀ (i : ι) (D : Set (Belief Ω)), MeasurableSet D → ∀ (ai : A i) (θi : Θ i) (ω : Ω),
    ∫ μ in {μ : ι → Belief Ω | μ i ∈ D},
      (αi i θi (μ i) ai - interim M ω (fun θ a => αbar θ ω μ a) i θi ai) ∂(β ω) = 0) ∧
  -- IC and IR on the support of `µ0 ⊗ β`
  ∀ μ ∈ (beliefDistN M.μ0 β).support, ∀ i,
    ICAtI M i ((μ i : Belief Ω) : Ω → ℝ) (fun θi => αi i θi (μ i)) ∧
    IRAtI M i ((μ i : Belief Ω) : Ω → ℝ) (fun θi => αi i θi (μ i))

/-- `ϑ` is implementable by an IC and IR generalized two-stage mechanism:
`ϑ(a,θ,ω) = µ0(ω) f(θ|ω) ∫ α(a|θ,ω,µ) β(dµ|ω)` (item 1 of Definition 4, Equation B.1). -/
def GenTwoStageImplementable (M : MAModel ι Ω Θ A) (ϑ : (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ) :
    Prop :=
  ∃ β αi αbar, IsICIRGenTwoStage M β αi αbar ∧
    ϑ = fun a θ ω => M.μ0 ω * typeProb M ω θ * ∫ μ, αbar θ ω μ a ∂(β ω)

end CalibMechDesign


