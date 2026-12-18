-- Prove2me | Definitions.hex_b6.hex_26.Def_SFTvsICL_Game
-- name    : SFTvsICL_Game
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:58.817516+00:00
-- url     : https://prove2.me/theorems/b6263c52-7f37-56d6-b672-d5a7047839f1
-- title:
--   LLM-Serving Congestion Game: cost (2.6), best responses, congestion (2.7), equilibrium (Definition 2.1)
-- statement:
--   The general LLM-Serving Congestion Game of Section 2.2 (pp. 8–10).
--
--   * Algorithms $\mathcal A=\{\mathrm{ICL},\mathrm{SFT}\}$; the platform offers the algorithms in a `menu`: all of them in the full game, $\{\mathrm{ICL}\}$ in the ICL game of Section 5.
--   * Actions $(a,\tilde N)\in\mathcal A\times[0,\infty)$; $\tilde N$ is in $\mathbb R_{\ge0}$.
--   * Data of a game: a type space with distribution $T$, an extended-real error $E_a(t,\tilde N)$, rates $R_a$, a price $p$, and $h:\mathbb R_{\ge0}\to\mathbb R$.
--   * The regularity conditions on $h$ (p. 9): $h\ge0$, strictly increasing, and $h(x)\to\infty$.
--   * Cost (2.6): $C(t,(a,\tilde N),R)=E_a(t,\tilde N)+R_a\tilde N(p+h(R))$.
--   * Best responses: $BR(t,R)$ is the set of offered actions that minimize $C(t,\cdot,R)$ over the offered actions.
--   * A policy profile is a Markov kernel $\pi$ from types to actions, i.e. a measurable assignment of a probability distribution $\pi_t$.
--   * Congestion (2.7): $R(\pi)=\int_T\int R_a\tilde N\,\pi_t(da,d\tilde N)\,T(dt)$, a lower integral in $[0,\infty]$.
--   * **Definition 2.1**: $(\pi^*,R^*)$ with $R^*\ge0$ is an equilibrium if for $T$-a.e. $t$ almost every action of $\pi^*_t$ is a best response at $R^*$ (optimality, $\pi^*_t(BR(t,R^*))=1$), and $R^*=R(\pi^*)$ (consistency).
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Section 2.2 (pp. 8–10, (2.6), (2.7), Definition 2.1)

import Mathlib

/-!
# The LLM-Serving Congestion Game (Section 2.2)

Zhang, Yang and Bergemann, arXiv:2607.14371v1, Section 2.2 (pp. 8–10, (2.5)–(2.7),
Definition 2.1).

A general LLM-Serving Congestion Game (LSCG): a measurable type space `Θ` with a type distribution
`T`, algorithms `A = {ICL, SFT}` (the platform offers a `menu ⊆ A`), actions `(a, Ñ)` with
`Ñ ∈ [0, ∞)`, an error function `E_a(t, Ñ)` (extended-real valued, since the SFT error at
`Ñ = 0` is `+∞`), per-sample resource rates `R_a`, a price `p` and a congestion function
`h : ℝ≥0 → ℝ`. Cost (2.6): `C(t, (a, Ñ), R) = E_a(t, Ñ) + R_a Ñ (p + h(R))`. A policy profile is a
Markov kernel `π : Θ → Δ(A × [0, ∞))` (a measurable map into probability measures); the
congestion (2.7) is `R(π) = ∫_T ∫ R_a Ñ π_t(a, dÑ) T(dt)` (a lower integral in `ℝ≥0∞`).
-/

namespace SFTvsICL

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-- The personalization algorithms `A = {ICL, SFT}`. -/
inductive Alg
  | ICL
  | SFT
  deriving DecidableEq

instance : MeasurableSpace Alg := ⊤

instance : DiscreteMeasurableSpace Alg := ⟨fun _ => trivial⟩

/-- An action `ā = (a, Ñ) ∈ A × [0, ∞)`. -/
abbrev Action := Alg × ℝ≥0

/-- The regularity conditions on `h` (p. 9): non-negative, strictly increasing, unbounded
(`lim_{x→∞} h(x) = ∞`). -/
def IsRegularCongestion (h : ℝ≥0 → ℝ) : Prop :=
  (∀ x, 0 ≤ h x) ∧ StrictMono h ∧ Tendsto h atTop atTop

/-- An LLM-Serving Congestion Game (Section 2.2). -/
structure LSCG (Θ : Type*) [MeasurableSpace Θ] where
  /-- the learning error `E_a(t, Ñ)` of (2.5) -/
  err : Θ → Alg → ℝ≥0 → EReal
  /-- resource units per sample `R_a` -/
  rate : Alg → ℝ
  /-- unit resource price `p` -/
  price : ℝ
  /-- congestion function `h` -/
  cong : ℝ≥0 → ℝ
  /-- type distribution `T` -/
  typeDist : Measure Θ
  /-- the algorithms the platform offers (`univ` for the full game, `{ICL}` for the ICL game) -/
  menu : Set Alg

namespace LSCG

variable {Θ : Type*} [MeasurableSpace Θ] (G : LSCG Θ)

/-- Cost (2.6): `C(t, (a, Ñ), R) = E_a(t, Ñ) + R_a Ñ (p + h(R))`. -/
noncomputable def cost (t : Θ) (x : Action) (R : ℝ≥0) : EReal :=
  G.err t x.1 x.2 + ((G.rate x.1 * (x.2 : ℝ) * (G.price + G.cong R) : ℝ) : EReal)

/-- Best responses (Definition 2.1): `BR(t, R) = argmin_{(a, Ñ)} C(t, (a, Ñ), R)` over the offered
actions. -/
def BR (t : Θ) (R : ℝ≥0) : Set Action :=
  {x | x.1 ∈ G.menu ∧ ∀ y : Action, y.1 ∈ G.menu → G.cost t x R ≤ G.cost t y R}

/-- Congestion (2.7): `R(π) = Σ_a R_a ∫_0^∞ Ñ ∫_T π_t(a, dÑ) T(dt)`. -/
noncomputable def congestion (π : Kernel Θ Action) : ℝ≥0∞ :=
  ∫⁻ t, ∫⁻ x, ENNReal.ofReal (G.rate x.1 * (x.2 : ℝ)) ∂(π t) ∂G.typeDist

/-- Definition 2.1: `(π*, R*)` is an equilibrium if `π*` is a policy profile (a Markov kernel),
`π*_t(BR(t, R*)) = 1` for `T`-a.e. `t` (optimality), and `R* = R(π*)` (consistency). -/
def IsEquilibrium (π : Kernel Θ Action) (R : ℝ≥0) : Prop :=
  IsMarkovKernel π ∧ (∀ᵐ t ∂G.typeDist, ∀ᵐ x ∂(π t), x ∈ G.BR t R) ∧ G.congestion π = R

end LSCG

end SFTvsICL


