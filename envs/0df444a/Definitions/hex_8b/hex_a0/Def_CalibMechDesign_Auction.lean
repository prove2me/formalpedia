-- Prove2me | Definitions.hex_8b.hex_a0.Def_CalibMechDesign_Auction
-- name    : CalibMechDesign_Auction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:28.531014+00:00
-- url     : https://prove2.me/theorems/8ba0d344-75cd-5408-b2b0-3147ed911e73
-- title:
--   The calibrated auction model: Myerson regularity, calibrated and Myersonian auctions, W_cal and W_My
-- statement:
--   Section 4.3. A single good, bidders $i\in[N]$ with $\theta_i\in[0,1]$, $\theta_i\sim F_i$ (full-support density $f_i$), independent of each other and of the state $\omega=(\omega_i,\omega_{0i})_i\in\mathbb R^{2N}_+$ with prior $\mu_0$. Allocations $q\in[0,1]^N$, $\sum_iq_i\le1$; bidder payoff $q_i(\omega_i\theta_i+\omega_{0i})-t_i$; designer payoff $\sum_iq_iw_i(\theta,\omega)+\sum_it_i$.
--
--   1. **Myerson regular**: $\theta_i-\frac{1-F_i(\theta_i)}{f_i(\theta_i)}$ is defined and nondecreasing on $[0,1]$.
--   2. **Calibrated auction** $(q,t)(\theta,\omega,\varepsilon)$: bidder $i$'s signal is her interim rule $\theta_i\mapsto(E_{\theta_{-i}}q_i,E_{\theta_{-i}}t_i)$; IC and IR hold for almost every signal given her posterior means of $(\omega_i,\omega_{0i})$; $W_{\rm cal}$ is the optimal calibrated payoff.
--   3. **Myersonian benchmark**: $(q,t)(\theta,\omega)$ with Bayesian IC and IR on average over $\omega$ and $\theta_{-i}$; $W_{\rm My}$ its optimal payoff.
--
--   **Formalization Note** Payoffs are linear in $(q,t)$, so lotteries are represented by their means. The state space is $\mathbb R^{2N}$ with an arbitrary prior; integrability of $\omega_i,\omega_{0i}$ and $w_i$ is assumed so that all payoffs are defined. Values are suprema in `EReal`.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Section 4.3, pp. 25–26 (PDF 26–27)

import Mathlib
import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

/-!
# The optimal calibrated auction (Section 4.3)

Doval and Smolin, *Calibrated Mechanism Design*, arXiv:2512.17858v2, Section 4.3
(pp. 25–26, PDF 26–27) and the proof of Proposition 5 (Appendix D.2, PDF 62–63).

**Formalization Note.**
* Bidders are a finite type `ι`; `θ_i ∈ [0,1]` has law `F_i` with density `f_i` and full support
  on `[0,1]`, independent across bidders and of the state. The state
  `ω = (ω_i, ω_0i)_i ∈ ℝ^{2N}_+` (a function `ι → ℝ × ℝ`) has an arbitrary prior `µ0`.
* An allocation is `q ∈ [0,1]^N` with `Σ_i q_i ≤ 1` (`q_i` is bidder `i`'s probability of getting
  the good) and transfers `t ∈ ℝ^N`; payoffs are linear in `(q,t)`, so a lottery over allocations
  is represented by its mean (and a lottery over calibrated signals by the coarser signal of
  means, which preserves every constraint and payoff). Mechanisms are `(q,t)(θ,ω,ε)`.
* Bidder `i`'s calibrated signal is her interim rule
  `θ_i ↦ (E_{θ_{-i}}[q_i], E_{θ_{-i}}[t_i])` on `[0,1]`. Her payoff
  `q_i(ω_i θ_i + ω_0i) − t_i` is linear in `ω`, so only her posterior means of `ω_i` and `ω_0i`
  given the signal enter IC and IR: they are given by a measurable map `m_i` of the signal
  characterized by `E[ω_i 1{s ∈ B}] = E[m_i(s)_1 1{s ∈ B}]` (conditional expectation). IC and IR
  hold for all `θ_i, θ_i' ∈ [0,1]` and almost every signal.
* Admissibility: joint measurability and integrability of all payoffs (definedness of the
  expectations).
* `W_cal` and `W_My` are suprema in `EReal` of attainable payoffs.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CalibMechDesign

/-- The data of the auction model of Section 4.3. -/
structure Auction (ι : Type*) where
  F : ι → Measure ℝ
  dens : ι → ℝ → ℝ
  μ0 : Measure (ι → ℝ × ℝ)
  w : ι → (ι → ℝ) → (ι → ℝ × ℝ) → ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standing assumptions of Section 4.3 (with the integrability needed for payoffs to be
defined). -/
def Auction.Standing (P : Auction ι) : Prop :=
  (∀ i, Measurable (P.dens i) ∧ (∀ x, 0 ≤ P.dens i x) ∧
    P.F i = volume.withDensity (fun x => ENNReal.ofReal (P.dens i x)) ∧
    IsProbabilityMeasure (P.F i) ∧ P.F i (Icc 0 1)ᶜ = 0 ∧
    ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < P.F i (Ioo a b)) ∧
  IsProbabilityMeasure P.μ0 ∧ (∀ᵐ ω ∂P.μ0, ∀ i, 0 ≤ (ω i).1 ∧ 0 ≤ (ω i).2) ∧
  (∀ i, Integrable (fun ω => (ω i).1) P.μ0 ∧ Integrable (fun ω => (ω i).2) P.μ0) ∧
  (∀ i, Measurable (fun p : (ι → ℝ) × (ι → ℝ × ℝ) => P.w i p.1 p.2)) ∧
  ∀ i, Integrable (fun p : (ι → ℝ) × (ι → ℝ × ℝ) => P.w i p.1 p.2)
    ((Measure.pi P.F).prod P.μ0)

/-- `F_i` is Myerson regular: the virtual value `θ − (1 − F_i(θ))/f_i(θ)` is defined
(`f_i > 0`) and nondecreasing on `[0,1]`. -/
def Auction.MyersonRegular (P : Auction ι) (i : ι) : Prop :=
  (∀ θ ∈ Icc (0 : ℝ) 1, 0 < P.dens i θ) ∧
    MonotoneOn (fun θ => θ - (1 - cdf (P.F i) θ) / P.dens i θ) (Icc 0 1)

/-- A feasible allocation: `q_i ∈ [0,1]`, `Σ_i q_i ≤ 1`. -/
def IsFeasibleAlloc (q : ι → ℝ) : Prop := (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ ∑ i, q i ≤ 1

/-- A calibrated auction mechanism `(q,t) : Θ × Ω × [0,1] → [0,1]^N × ℝ^N`. -/
structure AMech (ι : Type*) where
  q : (ι → ℝ) → (ι → ℝ × ℝ) → unitInterval → ι → ℝ
  t : (ι → ℝ) → (ι → ℝ × ℝ) → unitInterval → ι → ℝ

/-- Admissible mechanisms: feasible on `[0,1]^N`, jointly measurable, integrable transfers. -/
def AMech.Admissible (P : Auction ι) (m : AMech ι) : Prop :=
  (∀ θ ω ε, (∀ i, θ i ∈ Icc (0 : ℝ) 1) → IsFeasibleAlloc (m.q θ ω ε)) ∧
  (∀ i, Measurable (fun p : (ι → ℝ) × (ι → ℝ × ℝ) × unitInterval => m.q p.1 p.2.1 p.2.2 i)) ∧
  (∀ i, Measurable (fun p : (ι → ℝ) × (ι → ℝ × ℝ) × unitInterval => m.t p.1 p.2.1 p.2.2 i)) ∧
  ∀ i, Integrable (fun p : (ι → ℝ) × (ι → ℝ × ℝ) × unitInterval => m.t p.1 p.2.1 p.2.2 i)
    ((Measure.pi P.F).prod (P.μ0.prod volume))

/-- Bidder `i`'s interim allocation and transfer at report `θ_i`:
`(E_{θ_{-i} ~ F_{-i}}[q_i], E_{θ_{-i} ~ F_{-i}}[t_i])`. -/
noncomputable def Auction.interim (P : Auction ι) (m : AMech ι) (i : ι) (ω : ι → ℝ × ℝ)
    (ε : unitInterval) (θi : ℝ) : ℝ × ℝ :=
  (∫ θ, m.q (Function.update θ i θi) ω ε i ∂(Measure.pi P.F),
    ∫ θ, m.t (Function.update θ i θi) ω ε i ∂(Measure.pi P.F))

/-- Bidder `i`'s calibrated signal: her interim rule on `[0,1]`. -/
noncomputable def Auction.signal (P : Auction ι) (m : AMech ι) (i : ι) (ω : ι → ℝ × ℝ)
    (ε : unitInterval) : ↥(Icc (0 : ℝ) 1) → ℝ × ℝ :=
  fun θi => P.interim m i ω ε θi

/-- `mi` gives bidder `i`'s posterior means of `(ω_i, ω_0i)` given her signal. -/
def Auction.IsPosteriorMean (P : Auction ι) (m : AMech ι) (i : ι)
    (mi : (↥(Icc (0 : ℝ) 1) → ℝ × ℝ) → ℝ × ℝ) : Prop :=
  Measurable mi ∧ ∀ B : Set (↥(Icc (0 : ℝ) 1) → ℝ × ℝ), MeasurableSet B →
    ∫ p in {p : (ι → ℝ × ℝ) × unitInterval | P.signal m i p.1 p.2 ∈ B}, (p.1 i).1
        ∂(P.μ0.prod volume) =
      ∫ p in {p : (ι → ℝ × ℝ) × unitInterval | P.signal m i p.1 p.2 ∈ B},
        (mi (P.signal m i p.1 p.2)).1 ∂(P.μ0.prod volume) ∧
    ∫ p in {p : (ι → ℝ × ℝ) × unitInterval | P.signal m i p.1 p.2 ∈ B}, (p.1 i).2
        ∂(P.μ0.prod volume) =
      ∫ p in {p : (ι → ℝ × ℝ) × unitInterval | P.signal m i p.1 p.2 ∈ B},
        (mi (P.signal m i p.1 p.2)).2 ∂(P.μ0.prod volume)

/-- Every bidder's IC and IR hold under her calibrated information structure. -/
def Auction.CalibICIR (P : Auction ι) (m : AMech ι) : Prop :=
  ∀ i, ∃ mi, P.IsPosteriorMean m i mi ∧ ∀ᵐ p ∂(P.μ0.prod volume),
    ∀ θi ∈ Icc (0 : ℝ) 1, ∀ θi' ∈ Icc (0 : ℝ) 1,
      let s := P.signal m i p.1 p.2
      let v := (mi s).1 * θi + (mi s).2
      (P.interim m i p.1 p.2 θi').1 * v - (P.interim m i p.1 p.2 θi').2 ≤
          (P.interim m i p.1 p.2 θi).1 * v - (P.interim m i p.1 p.2 θi).2 ∧
        0 ≤ (P.interim m i p.1 p.2 θi).1 * v - (P.interim m i p.1 p.2 θi).2

/-- The designer's expected payoff `E[Σ_i q_i w_i(θ,ω) + Σ_i t_i]`. -/
noncomputable def Auction.value (P : Auction ι) (m : AMech ι) : ℝ :=
  ∫ p : (ι → ℝ) × (ι → ℝ × ℝ) × unitInterval,
    ∑ i, (m.q p.1 p.2.1 p.2.2 i * P.w i p.1 p.2.1 + m.t p.1 p.2.1 p.2.2 i)
    ∂((Measure.pi P.F).prod (P.μ0.prod volume))

/-- `W_cal`: the optimal calibrated payoff. -/
noncomputable def Auction.Wcal (P : Auction ι) : EReal :=
  sSup {x : EReal | ∃ m, m.Admissible P ∧ P.CalibICIR m ∧ x = (P.value m : EReal)}

/-- A Myersonian mechanism: `(q,t)(θ,ω)` with Bayesian IC and IR on average over `ω` and
`θ_{-i}`; it is the calibrated mechanism format without the device. -/
noncomputable def Auction.myPay (P : Auction ι) (m : AMech ι) (i : ι) (θi θi' : ℝ) : ℝ :=
  ∫ p : (ι → ℝ) × (ι → ℝ × ℝ),
    (m.q (Function.update p.1 i θi') p.2 0 i * ((p.2 i).1 * θi + (p.2 i).2) -
      m.t (Function.update p.1 i θi') p.2 0 i) ∂((Measure.pi P.F).prod P.μ0)

/-- `W_My`: the optimal payoff of the Myersonian benchmark (mechanisms that do not use the
device, IC and IR on average over the state). -/
noncomputable def Auction.WMy (P : Auction ι) : EReal :=
  sSup {x : EReal | ∃ m : AMech ι, m.Admissible P ∧ (∀ θ ω ε, m.q θ ω ε = m.q θ ω 0 ∧
      m.t θ ω ε = m.t θ ω 0) ∧
    (∀ i, ∀ θi ∈ Icc (0 : ℝ) 1, 0 ≤ P.myPay m i θi θi ∧
      ∀ θi' ∈ Icc (0 : ℝ) 1, P.myPay m i θi θi' ≤ P.myPay m i θi θi) ∧
    x = (P.value m : EReal)}

end CalibMechDesign


