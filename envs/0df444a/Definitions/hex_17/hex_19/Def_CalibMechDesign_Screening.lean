-- Prove2me | Definitions.hex_17.hex_19.Def_CalibMechDesign_Screening
-- name    : CalibMechDesign_Screening
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:10.301214+00:00
-- url     : https://prove2.me/theorems/1719746b-2eaa-592b-9141-2621a1cd74af
-- title:
--   Calibrated screening with a continuum of types: W(µ), φD_full, the Myersonian benchmark and the virtual surplus
-- statement:
--   Sections 4.1–4.2. $N=1$, $\Theta=[\underline\theta,\overline\theta]$, type law $F$ with density $f$ and full support, independent of $\omega$; $A=[0,\bar q]\times\mathbb R$; payoffs $u(q,\theta,\omega)-t$ (agent) and $w(q,\theta,\omega)+t$ (designer); the outside option $(0,0)$ is worth $0$ to both; $\{\theta\mapsto u(q,\theta,\omega)\}$ is equi-Lipschitz on $\Theta$ for each $\omega$.
--
--   1. **$W(\mu)$** (program (8)): the supremum of $\int[w(q(\theta),\theta\mid\mu)+t(\theta)]F(d\theta)$ over deterministic $(q,t):\Theta\to[0,\bar q]\times\mathbb R$ that are IR and IC for $u(\cdot\mid\mu)=\sum_\omega\mu(\omega)u(\cdot,\omega)$.
--   2. **Calibrated mechanisms** $(\xi,t)(\theta,\omega,\varepsilon)$ with $\xi\in\Delta([0,\bar q])$: IC and IR for almost every signal of the calibrated information structure (the whole menu), $W_{\rm cal}$ and $W^D_{\rm cal}$ (deterministic: $\xi$ a Dirac mass); **$\varphi^D_{\rm full}$**: deterministic, and for every $(\omega,\varepsilon)$ optimal in program (8) at $\delta_\omega$.
--   3. **Myersonian benchmark** $\mathrm{OPT}_{\rm My}$: $(\xi,t):\Theta\times\Omega\to\Delta([0,\bar q])\times\mathbb R$ with IR and IC on average over $\omega\sim\mu_0$; $W_{\rm My}$, $W^D_{\rm My}$.
--   4. **Virtual surplus** $J((q,\theta,\omega);F)=w+u-u_2\frac{1-F(\theta)}{f(\theta)}$, defined where $u(q,\cdot,\omega)$ is differentiable and $f(\theta)>0$; supermodularity of $u$ and of $J$.
--   5. **Proposition 3's model**: $\Omega=\{\omega_1,\omega_2\}$, $u(q,\theta,\omega_2)=q\theta$, $u(q,\theta,\omega_1)=q(c-b\theta)$; $W$ as a function of $\mu=\Pr(\omega_2)$; the concavification of $W$ over finite Bayes-plausible splits.
--
--   **Formalization Note** Values are suprema in `EReal` (each value set contains the null mechanism, value $0$). Transfers enter through their mean (quasilinearity, footnote 26). Mechanisms are measurable with integrable payoffs, so every expectation is defined. The continuum calibrated framework is the extension announced in footnote 21.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Sections 4.1–4.2, pp. 18–24 (PDF 19–25)

import Mathlib
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

/-!
# Calibrated screening with a continuum of types (Sections 4.1–4.2)

Doval and Smolin, *Calibrated Mechanism Design*, arXiv:2512.17858v2, Section 4.1 (pp. 18–22,
PDF 19–23: the model, program (8), `J`, `φD_full`, the two-state model of Proposition 3) and
Section 4.2 (pp. 22–24, PDF 23–25: `OPT_My`, (IM), `W^D_My`, `W^D_cal`, `W_cal`).

**Formalization Note.**
* `N = 1`, `Θ = [θl, θh]` with `θl < θh`, the type law `F` is a probability measure on `ℝ`
  carried by `Θ` with a density `dens` and full support on `Θ`; types are independent of `ω`.
  `A = [0, q̄] × ℝ`; the outside option `(0,0) ∈ A` (so `0 ≤ q̄`) is worth `0` to both parties:
  `u(0,θ,ω) = 0 = w(0,θ,ω)`. Equi-Lipschitz: for each `ω` some `L_ω > 0` bounds
  `|u(q,θ,ω) − u(q,θ',ω)| ≤ L_ω |θ − θ'|` on `[0,q̄] × Θ` (p. 19). Payoffs are jointly
  measurable (needed for the expectations to be defined).
* A (calibrated) mechanism is `θ, ω, ε ↦ (ξ, t)` with `ξ ∈ Δ([0,q̄])` a lottery over `q` and
  `t ∈ ℝ` a transfer: with quasilinear payoffs only the `q`-lottery and the expected transfer
  matter (footnote 26), and replacing a transfer lottery by its mean coarsens the calibrated
  signal and preserves every constraint and payoff, so no designer value changes. A mechanism is
  *deterministic* when every `ξ` is a Dirac mass (Section 4.1: no randomization beyond
  `Ω × [0,1]`).
* Admissibility (`SMech.Admissible`): measurability in `(θ,ε)` and integrability of all payoffs,
  so that every expectation in the paper is defined.
* The calibrated information structure of the continuum model is the whole menu
  `π(ω,ε) = (θ ↦ (ξ, t)(θ,ω,ε)) : Θ → Δ(ℝ) × ℝ` (product σ-algebra); conditioning uses a posterior
  map as in the finite model (`IsPosteriorMap`). Types are independent of `ω`, so the agent's
  belief after the signal is the posterior itself. IC and IR hold for every `θ, θ' ∈ Θ` and almost
  every signal.
* `W(µ)` (program (8)) and all optimal values are suprema in `EReal` of the attainable payoffs;
  every value set contains the null mechanism (value `0`), so they lie in `[0, ⊤]`. `W(µ)` is
  defined for any weight vector `µ : Ω → ℝ`; the paper evaluates it on `Δ(Ω)`.
* `J((q,θ,ω);F) = w + u − u₂ (1 − F(θ))/f(θ)` uses `deriv` for `u₂`; it is *defined* at `(q,θ,ω)`
  when `u(q,·,ω)` is differentiable at `θ` and `f(θ) > 0` (`JDefined`); hypotheses about `J` are
  imposed where it is defined (the paper notes `u₂` exists only almost everywhere).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CalibMechDesign

/-- The data of the screening model of Section 4.1. -/
structure Screening (Ω : Type*) where
  θl : ℝ
  θh : ℝ
  qbar : ℝ
  F : Measure ℝ
  dens : ℝ → ℝ
  μ0 : Ω → ℝ
  u : ℝ → ℝ → Ω → ℝ
  w : ℝ → ℝ → Ω → ℝ

variable {Ω : Type*} [Fintype Ω]

/-- The standing assumptions of Section 4.1 (pp. 18–19, PDF 19–20). -/
def Screening.Standing (P : Screening Ω) : Prop :=
  P.θl < P.θh ∧ 0 ≤ P.qbar ∧ P.μ0 ∈ stdSimplex ℝ Ω ∧
  Measurable P.dens ∧ (∀ x, 0 ≤ P.dens x) ∧
  P.F = volume.withDensity (fun x => ENNReal.ofReal (P.dens x)) ∧ IsProbabilityMeasure P.F ∧
  P.F (Icc P.θl P.θh)ᶜ = 0 ∧
  (∀ a b, P.θl ≤ a → a < b → b ≤ P.θh → 0 < P.F (Ioo a b)) ∧
  (∀ θ ω, P.u 0 θ ω = 0) ∧ (∀ θ ω, P.w 0 θ ω = 0) ∧
  (∀ ω, ∃ L : ℝ, 0 < L ∧ ∀ q ∈ Icc 0 P.qbar, ∀ θ ∈ Icc P.θl P.θh, ∀ θ' ∈ Icc P.θl P.θh,
    |P.u q θ ω - P.u q θ' ω| ≤ L * |θ - θ'|) ∧
  (∀ ω, Measurable (fun p : ℝ × ℝ => P.u p.1 p.2 ω)) ∧
  (∀ ω, Measurable (fun p : ℝ × ℝ => P.w p.1 p.2 ω))

/-- State-independent type ranking: `u(·,·,ω)` is supermodular in `(q,θ)` on `[0,q̄] × Θ` for
every `ω`. -/
def Screening.SupermodularU (P : Screening Ω) : Prop :=
  ∀ ω, ∀ q ∈ Icc 0 P.qbar, ∀ q' ∈ Icc 0 P.qbar, q ≤ q' →
    ∀ θ ∈ Icc P.θl P.θh, ∀ θ' ∈ Icc P.θl P.θh, θ ≤ θ' →
      P.u q' θ ω - P.u q θ ω ≤ P.u q' θ' ω - P.u q θ' ω

/-! ### Program (8): the designer's value `W(µ)` at a belief -/

/-- `u(q,θ|µ) = Σ_ω µ(ω) u(q,θ,ω)`. -/
def Screening.uAt (P : Screening Ω) (μ : Ω → ℝ) (q θ : ℝ) : ℝ := ∑ ω, μ ω * P.u q θ ω

/-- `w(q,θ|µ) = Σ_ω µ(ω) w(q,θ,ω)`. -/
def Screening.wAt (P : Screening Ω) (μ : Ω → ℝ) (q θ : ℝ) : ℝ := ∑ ω, μ ω * P.w q θ ω

/-- A deterministic direct mechanism `(q,t) : Θ → [0,q̄] × ℝ` that is measurable with an
integrable payoff at `µ`, and IR and IC for `u(·|µ)` (constraints of program (8)). -/
def Screening.MenuFeasible (P : Screening Ω) (μ : Ω → ℝ) (q t : ℝ → ℝ) : Prop :=
  Measurable q ∧ Measurable t ∧ (∀ θ ∈ Icc P.θl P.θh, q θ ∈ Icc 0 P.qbar) ∧
  Integrable (fun θ => P.wAt μ (q θ) θ + t θ) P.F ∧
  ∀ θ ∈ Icc P.θl P.θh, 0 ≤ P.uAt μ (q θ) θ - t θ ∧
    ∀ θ' ∈ Icc P.θl P.θh, P.uAt μ (q θ') θ - t θ' ≤ P.uAt μ (q θ) θ - t θ

/-- The objective of program (8). -/
noncomputable def Screening.menuValue (P : Screening Ω) (μ : Ω → ℝ) (q t : ℝ → ℝ) : ℝ :=
  ∫ θ, (P.wAt μ (q θ) θ + t θ) ∂P.F

/-- `W(µ)`, the value of program (8). -/
noncomputable def Screening.W (P : Screening Ω) (μ : Ω → ℝ) : EReal :=
  sSup {x : EReal | ∃ q t, P.MenuFeasible μ q t ∧ x = (P.menuValue μ q t : EReal)}

/-! ### Calibrated mechanisms in the screening model -/

/-- A mechanism `(ξ,t) : Θ × Ω × [0,1] → Δ([0,q̄]) × ℝ`. -/
structure SMech (Ω : Type*) where
  ξ : ℝ → Ω → unitInterval → Measure ℝ
  t : ℝ → Ω → unitInterval → ℝ

/-- The deterministic mechanism with allocation `q` and transfer `t`. -/
noncomputable def SMech.ofDet (q t : ℝ → Ω → unitInterval → ℝ) : SMech Ω where
  ξ := fun θ ω ε => Measure.dirac (q θ ω ε)
  t := t

/-- The agent's expected payoff `Σ_ω µ(ω) (∫ u(q,θ,ω) dξ − t)` from the lottery/transfer pair
`x = (ξ, t)` at belief weights `µ`. -/
noncomputable def Screening.pay (P : Screening Ω) (μ : Ω → ℝ) (θ : ℝ) (x : Measure ℝ × ℝ) : ℝ :=
  ∑ ω, μ ω * ((∫ q, P.u q θ ω ∂x.1) - x.2)

/-- Admissible mechanisms: lotteries on `[0,q̄]`, joint measurability in `(θ,ε)`, integrable
payoffs. -/
def SMech.Admissible (P : Screening Ω) (m : SMech Ω) : Prop :=
  (∀ θ ω ε, IsProbabilityMeasure (m.ξ θ ω ε) ∧ m.ξ θ ω ε (Icc 0 P.qbar)ᶜ = 0) ∧
  (∀ ω, Measurable (fun p : ℝ × unitInterval => m.ξ p.1 ω p.2)) ∧
  (∀ ω, Measurable (fun p : ℝ × unitInterval => m.t p.1 ω p.2)) ∧
  (∀ θ θ' ω ε, Integrable (fun q => P.u q θ' ω) (m.ξ θ ω ε) ∧
    Integrable (fun q => P.w q θ ω) (m.ξ θ ω ε)) ∧
  ∀ ω, Integrable (fun p : ℝ × unitInterval => (∫ q, P.w q p.1 ω ∂(m.ξ p.1 ω p.2)) +
    m.t p.1 ω p.2) (P.F.prod volume)

/-- The calibrated information structure: the menu `θ ↦ (ξ,t)(θ,ω,ε)` on `Θ`. -/
def Screening.signal (P : Screening Ω) (m : SMech Ω) (ω : Ω) (ε : unitInterval) :
    ↥(Icc P.θl P.θh) → Measure ℝ × ℝ :=
  fun θ => (m.ξ θ ω ε, m.t θ ω ε)

/-- `m` is IC and IR under its calibrated information structure. -/
def Screening.CalibICIR (P : Screening Ω) (m : SMech Ω) : Prop :=
  ∃ T : (↥(Icc P.θl P.θh) → Measure ℝ × ℝ) → Belief Ω,
    IsPosteriorMap P.μ0 (P.signal m) T ∧
    ∀ ω, 0 < P.μ0 ω → ∀ᵐ ε ∂(volume : Measure unitInterval),
      ∀ θ θ' : ↥(Icc P.θl P.θh),
        P.pay ((T (P.signal m ω ε) : Belief Ω) : Ω → ℝ) θ (P.signal m ω ε θ') ≤
            P.pay ((T (P.signal m ω ε) : Belief Ω) : Ω → ℝ) θ (P.signal m ω ε θ) ∧
          0 ≤ P.pay ((T (P.signal m ω ε) : Belief Ω) : Ω → ℝ) θ (P.signal m ω ε θ)

/-- The designer's expected payoff `E[w(ξ,θ,ω) + t]`. -/
noncomputable def Screening.value (P : Screening Ω) (m : SMech Ω) : ℝ :=
  ∑ ω, P.μ0 ω * ∫ p : ℝ × unitInterval, ((∫ q, P.w q p.1 ω ∂(m.ξ p.1 ω p.2)) + m.t p.1 ω p.2)
    ∂(P.F.prod volume)

/-- `m` is deterministic: every lottery is a Dirac mass. -/
def SMech.IsDet (m : SMech Ω) : Prop := ∀ θ ω ε, ∃ q : ℝ, m.ξ θ ω ε = Measure.dirac q

/-- `W_cal`: the optimal calibrated payoff. -/
noncomputable def Screening.Wcal (P : Screening Ω) : EReal :=
  sSup {x : EReal | ∃ m, m.Admissible P ∧ P.CalibICIR m ∧ x = (P.value m : EReal)}

/-- `W^D_cal`: the optimal payoff among deterministic calibrated mechanisms. -/
noncomputable def Screening.WDcal (P : Screening Ω) : EReal :=
  sSup {x : EReal | ∃ m, m.Admissible P ∧ m.IsDet ∧ P.CalibICIR m ∧ x = (P.value m : EReal)}

/-- `φD_full`: a deterministic admissible mechanism `(q,t)` such that for every `(ω,ε)`,
`(q,t)(·,ω,ε)` is an optimal deterministic mechanism when the state `ω` is common knowledge
(program (8) at `δ_ω`, with its supremum attained). -/
def Screening.IsPhiDFull [DecidableEq Ω] (P : Screening Ω) (q t : ℝ → Ω → unitInterval → ℝ) :
    Prop :=
  (SMech.ofDet q t).Admissible P ∧ ∀ ω ε,
    P.MenuFeasible (Pi.single ω 1) (fun θ => q θ ω ε) (fun θ => t θ ω ε) ∧
      (P.menuValue (Pi.single ω 1) (fun θ => q θ ω ε) (fun θ => t θ ω ε) : EReal) =
        P.W (Pi.single ω 1)

/-! ### The Myersonian benchmark (Section 4.2) -/

/-- A Myersonian mechanism `(ξ,t) : Θ × Ω → Δ([0,q̄]) × ℝ`. -/
structure MyMech (Ω : Type*) where
  ξ : ℝ → Ω → Measure ℝ
  t : ℝ → Ω → ℝ

/-- Admissible Myersonian mechanisms (measurable in `θ`, integrable payoffs). -/
def MyMech.Admissible (P : Screening Ω) (m : MyMech Ω) : Prop :=
  (∀ θ ω, IsProbabilityMeasure (m.ξ θ ω) ∧ m.ξ θ ω (Icc 0 P.qbar)ᶜ = 0) ∧
  (∀ ω, Measurable (fun θ => m.ξ θ ω)) ∧ (∀ ω, Measurable (fun θ => m.t θ ω)) ∧
  (∀ θ θ' ω, Integrable (fun q => P.u q θ' ω) (m.ξ θ ω) ∧ Integrable (fun q => P.w q θ ω) (m.ξ θ ω)) ∧
  ∀ ω, Integrable (fun θ => (∫ q, P.w q θ ω ∂(m.ξ θ ω)) + m.t θ ω) P.F

/-- The agent's expected payoff `E_{µ0}[u(ξ(θ',ω),θ,ω) − t(θ',ω)]` from reporting `θ'` when her
type is `θ`. -/
noncomputable def MyMech.pay (P : Screening Ω) (m : MyMech Ω) (θ θ' : ℝ) : ℝ :=
  ∑ ω, P.μ0 ω * ((∫ q, P.u q θ ω ∂(m.ξ θ' ω)) - m.t θ' ω)

/-- IR and IC on average over `ω ~ µ0` (constraints of `OPT_My`). -/
def MyMech.ICIR (P : Screening Ω) (m : MyMech Ω) : Prop :=
  ∀ θ ∈ Icc P.θl P.θh, 0 ≤ m.pay P θ θ ∧ ∀ θ' ∈ Icc P.θl P.θh, m.pay P θ θ' ≤ m.pay P θ θ

/-- The objective of `OPT_My`: `∫ E_{µ0}[w(ξ(θ,ω),θ,ω) + t(θ,ω)] F(dθ)`. -/
noncomputable def MyMech.value (P : Screening Ω) (m : MyMech Ω) : ℝ :=
  ∑ ω, P.μ0 ω * ∫ θ, ((∫ q, P.w q θ ω ∂(m.ξ θ ω)) + m.t θ ω) ∂P.F

/-- `m` is deterministic: every lottery is a Dirac mass. -/
def MyMech.IsDet (m : MyMech Ω) : Prop := ∀ θ ω, ∃ q : ℝ, m.ξ θ ω = Measure.dirac q

/-- `W_My`, the value of `OPT_My`. -/
noncomputable def Screening.WMy (P : Screening Ω) : EReal :=
  sSup {x : EReal | ∃ m : MyMech Ω, m.Admissible P ∧ m.ICIR P ∧ x = (m.value P : EReal)}

/-- `W^D_My`, the value of `OPT_My` among deterministic mechanisms. -/
noncomputable def Screening.WDMy (P : Screening Ω) : EReal :=
  sSup {x : EReal | ∃ m : MyMech Ω, m.Admissible P ∧ m.IsDet ∧ m.ICIR P ∧
    x = (m.value P : EReal)}

/-! ### The virtual surplus -/

/-- `J((q,θ,ω);F) = w(q,θ,ω) + u(q,θ,ω) − u₂(q,θ,ω) (1 − F(θ))/f(θ)`. -/
noncomputable def Screening.J (P : Screening Ω) (q θ : ℝ) (ω : Ω) : ℝ :=
  P.w q θ ω + P.u q θ ω - deriv (fun x => P.u q x ω) θ * (1 - cdf P.F θ) / P.dens θ

/-- `J((q,θ,ω);F)` is defined: `u(q,·,ω)` is differentiable at `θ` and `f(θ) > 0`. -/
def Screening.JDefined (P : Screening Ω) (q θ : ℝ) (ω : Ω) : Prop :=
  DifferentiableAt ℝ (fun x => P.u q x ω) θ ∧ 0 < P.dens θ

/-- The virtual surplus is supermodular in `(q,θ)` for every `ω`, wherever it is defined. -/
def Screening.SupermodularJ (P : Screening Ω) : Prop :=
  ∀ ω, ∀ q ∈ Icc 0 P.qbar, ∀ q' ∈ Icc 0 P.qbar, q ≤ q' →
    ∀ θ ∈ Icc P.θl P.θh, ∀ θ' ∈ Icc P.θl P.θh, θ ≤ θ' →
      P.JDefined q θ ω → P.JDefined q' θ ω → P.JDefined q θ' ω → P.JDefined q' θ' ω →
        P.J q' θ ω - P.J q θ ω ≤ P.J q' θ' ω - P.J q θ' ω

/-! ### The two-state model of Proposition 3 -/

/-- The two-state screening model of Proposition 3: `Ω = {ω₁, ω₂} = Fin 2` (`ω₁ = 0`,
`ω₂ = 1`), `u(q,θ,ω₂) = qθ`, `u(q,θ,ω₁) = q(c − bθ)`, prior `Pr(ω₂) = p0`. -/
def twoStateScreening (θl θh qbar : ℝ) (F : Measure ℝ) (dens : ℝ → ℝ) (c b p0 : ℝ)
    (w : ℝ → ℝ → Fin 2 → ℝ) : Screening (Fin 2) where
  θl := θl
  θh := θh
  qbar := qbar
  F := F
  dens := dens
  μ0 := ![1 - p0, p0]
  u := fun q θ ω => if ω = 1 then q * θ else q * (c - b * θ)
  w := w

/-- `W` as a function of `µ = Pr(ω₂) ∈ [0,1]`. -/
noncomputable def Screening.W2 (P : Screening (Fin 2)) (μ : ℝ) : EReal := P.W ![1 - μ, μ]

/-- The concavification of `V : [0,1] → EReal` at `p0` over finite Bayes-plausible splits:
the supremum of `Σ_k λ_k V(p_k)` over weights `λ ∈ Δ` and posteriors `p_k ∈ [0,1]` with mean
`p0`. -/
noncomputable def cavAt (V : ℝ → EReal) (p0 : ℝ) : EReal :=
  sSup {x : EReal | ∃ (n : ℕ) (lam p : Fin n → ℝ), (∀ k, 0 ≤ lam k) ∧ ∑ k, lam k = 1 ∧
    (∀ k, p k ∈ Icc (0 : ℝ) 1) ∧ ∑ k, lam k * p k = p0 ∧ x = ∑ k, (lam k : EReal) * V (p k)}

end CalibMechDesign


