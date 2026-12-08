-- Prove2me | Definitions.hex_85.hex_21.Def_WSSRobust_Estimation
-- name    : WSSRobust_Estimation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:33.809276+00:00
-- url     : https://prove2.me/theorems/85216d99-0d12-5ddf-aac3-e7f6f7492b5d
-- title:
--   Measurements and estimators, worst-case expected error, the minimax error $\eta^\star(n,d)$, the classes $M_\varepsilon$, $G_\theta$ and the eigenbasis mixture $\tau$
-- statement:
--   - A **protocol** on $n$ copies of $\mathbb C^d$ is a measurement, i.e. a POVM on an arbitrary measurable outcome space, together with a measurable estimator $\hat\vartheta:\text{outcomes}\to\mathbb R^d$. Its expected error on an input state $\omega$ for a target spectrum $t$ is $\mathbb E^\omega[\tfrac12\|\hat\vartheta-t\|_1]\in[0,\infty]$ under the Born law $F\mapsto\operatorname{Tr}[M(F)\omega]$.
--   - The **worst-case error** for a target $\varsigma$ against a class $A$ of inputs is $\sup_{\omega\in A}\mathbb E^\omega[\tfrac12\|\hat\vartheta-\operatorname{spec}\varsigma\|_1]$.
--   - **Minimax error** (Proposition 20(iv)): $\eta^\star(n,d)=\inf_{\text{measurements, estimators}}\sup_\varsigma\mathbb E^{\varsigma^{\otimes n}}[\tfrac12\|\hat\vartheta-\operatorname{spec}\varsigma\|_1]$.
--   - **Relaxed classes** (Definition 36): $M_\varepsilon(\rho)$ is the set of joint states with $T(\operatorname{Tr}_{\ne i}\omega,\rho)\le\varepsilon$ for every $i$, and $G_\theta(\rho)$ the set of joint states with $T(\omega,\rho^{\otimes n})\le\theta$.
--   - **Eigenbasis mixture** (eq. (44)): $\tau=\sum_kp_k(|v_k\rangle\langle v_k|)^{\otimes n}$. "$v$ is a sorted eigenbasis of $\rho$" means $(v_k)$ is orthonormal and $\rho=\sum_k\operatorname{spec}(\rho)_k|v_k\rangle\langle v_k|$.
--   - The probability of an event of $k$ independent runs on inputs $\omega_1,\dots,\omega_k$, under the product law $\prod_lP(\lambda^{(l)};\omega_l)$ (Corollary 43).
--
--   **Formalization Note** POVMs are the published `OperatorPOVM` (countably additive, any measurable outcome space), with outcome types in `Type`. Errors are $[0,\infty]$-valued lower integrals, so no integrability hypothesis is needed. The error of a non-state input is set to $0$; every input class used consists of states. $G_\theta$ uses the same formula for every real $\theta$.
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 19 (p. 13), Proposition 20 (iv) (p. 14), Definition 36 (p. 18), Proposition 37 (p. 18, eq. (44)), Corollary 43 (p. 24)

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables
import Definitions.hex_42.hex_5f.Def_QAlgorithms_Defs_GeneralPOVMs

noncomputable section

open scoped Matrix ENNReal
open MeasureTheory

/-!
# Measurements, estimators, worst-case error, η⋆, the relaxed classes M_ε, G_θ and τ

Visnevskyi–Mančinska, arXiv:2610.03582v3, Lemma 19 (p. 13), Proposition 20 (pp. 13–14),
Definition 36 (p. 18) and Proposition 37 (p. 18, eq. (44)).

A measurement on a finite register is a normalized operator measure on an arbitrary measurable
outcome space (published `QAlgorithms.Measurements.OperatorPOVM`, with Born law `bornLaw`,
`F ↦ Re Tr[M(F) ω]`); an estimator is a measurable map from the outcomes to `ℝ^d`. Expected
errors are `[0, ∞]`-valued lower integrals, so no integrability hypothesis is involved.
-/

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur QAlgorithms.Measurements

/-- A measurement on `n` copies of `ℂ^d` together with an estimator of the spectrum: a POVM on an
arbitrary measurable outcome space and a measurable estimator `ϑ̂ : outcomes → ℝ^d`
(Proposition 20(iii)–(iv), p. 14: "every measurement on n copies and every estimator"). -/
structure Protocol (d n : ℕ) where
  /-- The outcome space. -/
  Outcome : Type
  /-- Its σ-algebra. -/
  [measurableSpace : MeasurableSpace Outcome]
  /-- The measurement. -/
  povm : OperatorPOVM (Fin n → Fin d) Outcome
  /-- The estimator `ϑ̂`. -/
  estimator : Outcome → Fin d → ℝ
  /-- The estimator is measurable. -/
  measurable_estimator : Measurable estimator

attribute [instance] Protocol.measurableSpace

open Classical in
/-- The expected error `E^ω[½‖ϑ̂ − t‖₁] ∈ [0, ∞]` of the protocol `P` on the input state `ω` for
the target spectrum `t` (lower integral against the Born law; `0` if `ω` is not a state, which
never occurs for the inputs used). -/
def risk {d n : ℕ} (P : Protocol d n) (t : Fin d → ℝ) (ω : Op d n) : ℝ≥0∞ :=
  if h : IsDensityMatrix ω then
    ∫⁻ o, ENNReal.ofReal (tvDist (P.estimator o) t) ∂(bornLaw P.povm ω h)
  else 0

/-- The worst-case expected error of `P` for the target state `ς` when the adversary may present
any input in the class `A`: `sup_{ω ∈ A} E^ω[½‖ϑ̂ − spec ς‖₁] ∈ [0, ∞]`. -/
def worstRisk {d n : ℕ} (P : Protocol d n) (ς : Matrix (Fin d) (Fin d) ℂ) (A : Set (Op d n)) :
    ℝ≥0∞ :=
  ⨆ ω ∈ A, risk P (spec ς) ω

/-- Proposition 20(iv), p. 14: `η⋆(n, d)`, the minimax expected error of spectrum estimation on
the noiseless input: the infimum over all measurements on `n` copies and all estimators of
`sup_ς E^{ς^{⊗n}}[½‖ϑ̂ − spec ς‖₁]`, the supremum over all states `ς` on `ℂ^d`. -/
def etaStar (n d : ℕ) : ℝ≥0∞ :=
  ⨅ P : Protocol d n, ⨆ ς : {ς : Matrix (Fin d) (Fin d) ℂ // IsDensityMatrix ς},
    risk P (spec ς.1) (piKron n ς.1)

/-- Definition 36, p. 18: `M_ε` for the target `ρ`: the joint states `ω` on `(ℂ^d)^{⊗n}`
(arbitrary, possibly entangled and correlated) whose every single-copy marginal satisfies
`T(Tr_{≠i}[ω], ρ) ≤ ε`. -/
def marginalClass {d : ℕ} (n : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) : Set (Op d n) :=
  {ω | IsDensityMatrix ω ∧ ∀ i, traceDist (marginal i ω) ρ ≤ ε}

/-- Definition 36, p. 18: `G_θ` for the target `ρ`: the joint states with `T(ω, ρ^{⊗n}) ≤ θ`
(the same formula for every real `θ`; the paper takes `θ ∈ [0, ½)`). -/
def globalClass {d : ℕ} (n : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) : Set (Op d n) :=
  {ω | IsDensityMatrix ω ∧ traceDist ω (piKron n ρ) ≤ θ}

/-- Proposition 37, p. 18, eq. (44): the classically correlated eigenbasis mixture
`τ = Σ_k p_k (|v_k⟩⟨v_k|)^{⊗n}` (`pureDensity` is the published `|ψ⟩⟨ψ|`). -/
def eigenMixture {d : ℕ} (n : ℕ) (p : Fin d → ℝ) (v : Fin d → EuclideanSpace ℂ (Fin d)) :
    Op d n :=
  ∑ k, (p k : ℂ) • piKron n (pureDensity (v k))

/-- `ρ = Σ_k p_k |v_k⟩⟨v_k|` with `(v_k)` an orthonormal basis of `ℂ^d` and `p = spec ρ`:
an orthonormal eigenbasis of `ρ` listed along its non-increasing spectrum. -/
def IsSortedEigenbasis {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → EuclideanSpace ℂ (Fin d)) : Prop :=
  Orthonormal ℂ v ∧ ρ = ∑ k, (spec ρ k : ℂ) • pureDensity (v k)

end WSSRobust

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

open Classical in
/-- Corollary 43, p. 24: `k` independent runs of weak Schur sampling, run `l` on its own input
`ω_l` (a fresh batch of `n` copies): the probability of an event of the outcome tuple
`(λ^{(1)}, …, λ^{(k)})`, whose law is the product `∏_l P(λ^{(l)}; ω_l)`. -/
def batchProb {d n k : ℕ} (ωs : Fin k → Op d n) (E : (Fin k → Partition d n) → Prop) : ℝ :=
  ∑ Λ : Fin k → Partition d n, if E Λ then ∏ l, outcomeProb (ωs l) (Λ l) else 0

end WSSRobust


