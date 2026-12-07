-- Prove2me | Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
-- name    : SqueezeSense_GaussProtocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:18.397484+00:00
-- url     : https://prove2.me/theorems/b0c095ec-9042-547e-97da-51bd643aede2
-- title:
--   Gaussian protocols with squeezing bounded by $z$ and the success criteria of Problems 14, 17, 19, 56 and 2
-- statement:
--   **Gaussian protocols with squeezing bounded by $z$ (Definition 11), in phase space.**
--
--   1. **One experiment.** It starts at the current time $t_0$, lasts $d>0$, prepares a single-mode Gaussian state with first moment $\mu_0$ and covariance $(2\nu+1)O_\theta\mathrm{diag}(w^{-2},w^2)O_\theta^{\mathsf T}$ with $\nu\ge0$ and squeezing $1\le w\le z$, applies a chronological list of controls (at offsets in $[0,d]$, each a rotation $R_\phi$ followed by a displacement $D_r$), and ends with a Gaussian measurement. Between controls the signal displaces the first moment by $(\int f,0)$ over the elapsed interval; a rotation maps $(\mu,V)\mapsto(O_\phi\mu,O_\phi VO_\phi^{\mathsf T})$ and a displacement $\mu\mapsto\mu+r$.
--   2. **Measurements.** With a Gaussian seed of covariance $V_\sigma$ (any valid single-mode covariance, unbounded squeezing) the outcome law is $\mathcal N[\mu,(V+V_\sigma)/2]$ on $\mathbb R^2$ (B36); an ideal homodyne measurement of $\cos\theta\,\hat x+\sin\theta\,\hat p$ has outcome law $\mathcal N[u\cdot\mu,\,u^{\mathsf T}Vu/2]$, $u=(\cos\theta,\sin\theta)$ (B43).
--   3. **Protocols.** A protocol is a well-founded tree: at each node the learner stops with an answer, draws an internal uniform sample of $[0,1]^2$, or performs an experiment; the next node depends on the outcome. Experiments are back to back from time $0$. The protocol has **sensing time** $S$ if every experiment ends by $S$ (Definition 12); its adaptive choices are measurable.
--   4. **Success.** For a coefficient law, the success probability is the probability that the answer is correct. A protocol **solves** Problem 14 if it outputs $s$ with probability $\ge2/3$ for every hidden $s$; Problem 17 if, with $\bar s$ uniform among non-zero strings, $s\in\{0,\bar s\}$ equiprobable and $\bar s$ revealed after sensing, it decides $s$ correctly with probability $\ge2/3$; Problem 19 if it identifies $p$ and $q$ each with probability $\ge2/3$; Problem 56 (for a revealed $\bar s$) if it decides $s\in\{0,\bar s\}$ correctly with probability $\ge2/3$.
--   5. **Problem 2 families.** $c_T\in[T]$ with $c_T\le K T^{0.99}$, $p_T,q_T$ with matching marginals up to size $T-c_T$, and $\tfrac12\|p_T-q_T\|_1\ge 1/(K'T^{a})$.
--
--   **Formalization Note** The model is the phase-space (first moment / covariance) description of App. B, which determines all outcome laws of Definition 11; homodyne outcomes are recorded as $(x,0)\in\mathbb R^2$. The answer of Problem 17 is a decision rule applied to $\bar s$.
-- source:
--   arXiv:2609.38678v1, Definition 11 (p. 38), Definition 12 (p. 39), App. B.6 (Eqs. (B36), (B43), pp. 24-26), Problems 1, 2 (pp. 4-6), 14 (p. 40), 17 (pp. 41-42), 19 (p. 43), 56 (p. 115)

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal

/-!
# Gaussian protocols with squeezing bounded by `z` (Definition 11)

Phase-space model of App. B and E of arXiv:2609.38678v1. A single-mode Gaussian state is its first
moment `μ ∈ ℝ²` and covariance `V` (vacuum covariance `1`). The signal Hamiltonian `f(t) p̂` acting
over `[a, b]` with no control displaces `μ` by `(∫_a^b f, 0)` (Eq. (2)); a rotation `R_θ` maps
`(μ, V) ↦ (O_θ μ, O_θ V O_θᵀ)` and a displacement `D_r` maps `μ ↦ μ + r` (Eqs. (B20), (B22)).
A measurement with Gaussian seed `σ` has outcome law `N[μ, (V + V_σ)/2]` on `ℝ²` (B36); an ideal
homodyne measurement of `cos θ x̂ + sin θ p̂` has outcome law `N[u·μ, uᵀVu/2]`, `u = (cos θ, sin θ)`
(B43), recorded as `(x, 0) ∈ ℝ²`.

An adaptive protocol is a well-founded tree: at each node the learner either stops with an answer,
draws an internal random sample (uniform on `[0,1]²`, no sensing time), or performs one
prepare–evolve–measure experiment that starts at the current time and lasts `dur`; the next node
depends on the outcome. Experiments are performed back to back from time `0`.
-/

namespace SqueezeSense

open MeasureTheory ProbabilityTheory

/-- A control applied during an experiment: at time offset `time` (from the experiment's start),
the rotation `R_angle` followed by the displacement `D_disp`. -/
structure Ctrl where
  time : ℝ
  angle : ℝ
  disp : Fin 2 → ℝ

/-- The final Gaussian measurement of an experiment: a measurement whose Gaussian seed has
covariance `covOf ν θ w` (zero first moment), or an ideal homodyne measurement of
`cos θ x̂ + sin θ p̂`. -/
inductive GMeas
  | seeded (ν θ w : ℝ)
  | homodyne (θ : ℝ)

/-- One prepare–evolve–measure experiment: duration `dur`; prepared Gaussian state with first
moment `mean0` and covariance `covOf nu theta sq` (squeezing `sq`); a finite list of
rotation/displacement controls; a final Gaussian measurement. -/
structure GaussExp where
  dur : ℝ
  mean0 : Fin 2 → ℝ
  nu : ℝ
  theta : ℝ
  sq : ℝ
  ctrls : List Ctrl
  meas : GMeas

namespace GaussExp

/-- Phase-space evolution through the controls of an experiment started at absolute time `t0`
under the signal `f`: returns the offset of the last control, the first moment just after it and
the accumulated rotation. -/
noncomputable def evolveAux (f : ℝ → ℝ) (t0 : ℝ) :
    List Ctrl → ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ →
      ℝ × (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ
  | [], prev, μ, R => (prev, μ, R)
  | c :: cs, prev, μ, R =>
      evolveAux f t0 cs c.time
        ((rot c.angle).mulVec (μ + ![∫ s in (t0 + prev)..(t0 + c.time), f s, 0]) + c.disp)
        (rot c.angle * R)

/-- First moment of the state just before the final measurement. -/
noncomputable def outMean (e : GaussExp) (t0 : ℝ) (f : ℝ → ℝ) : Fin 2 → ℝ :=
  let r := evolveAux f t0 e.ctrls 0 e.mean0 1
  r.2.1 + ![∫ s in (t0 + r.1)..(t0 + e.dur), f s, 0]

/-- Covariance matrix of the state just before the final measurement. -/
noncomputable def outCov (e : GaussExp) (t0 : ℝ) (f : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let R := (evolveAux f t0 e.ctrls 0 e.mean0 1).2.2
  R * covOf e.nu e.theta e.sq * R.transpose

/-- The outcome law (on `ℝ²`) of the experiment started at absolute time `t0` under signal `f`:
(B36) for a seeded measurement, (B43) for a homodyne measurement (outcome `(x, 0)`). -/
noncomputable def outcome (e : GaussExp) (t0 : ℝ) (f : ℝ → ℝ) : Measure E2 :=
  match e.meas with
  | .seeded ν θ w =>
      multivariateGaussian (WithLp.toLp 2 (e.outMean t0 f))
        ((1 / 2 : ℝ) • (e.outCov t0 f + covOf ν θ w))
  | .homodyne θ =>
      (gaussianReal ((![Real.cos θ, Real.sin θ]) ⬝ᵥ e.outMean t0 f)
          (Real.toNNReal ((![Real.cos θ, Real.sin θ]) ⬝ᵥ
            ((e.outCov t0 f).mulVec ![Real.cos θ, Real.sin θ]) / 2))).map
        (fun x => vec2 x 0)

/-- Admissibility of an experiment in a Gaussian protocol with squeezing bounded by `z`: positive
duration; prepared state with `ν ≥ 0` and squeezing `1 ≤ sq ≤ z`; controls at offsets in
`[0, dur]`, in chronological order; a seeded measurement has a valid Gaussian seed (`ν ≥ 0`,
squeezing `w ≥ 1`, unbounded). -/
def ValidSq (z : ℝ) (e : GaussExp) : Prop :=
  0 < e.dur ∧ 0 ≤ e.nu ∧ 1 ≤ e.sq ∧ e.sq ≤ z ∧
    (∀ c ∈ e.ctrls, 0 ≤ c.time ∧ c.time ≤ e.dur) ∧
    e.ctrls.Pairwise (fun c d => c.time ≤ d.time) ∧
    (match e.meas with
      | .seeded ν _ w => 0 ≤ ν ∧ 1 ≤ w
      | .homodyne _ => True)

end GaussExp

/-- An adaptive Gaussian sensing protocol with answers in `α`, as a well-founded tree. -/
inductive GTree (α : Type)
  | stop (a : α)
  | coin (next : E2 → GTree α)
  | exp (e : GaussExp) (next : E2 → GTree α)

namespace GTree

variable {α : Type}

/-- Expected reward `E[g(answer)]` of the protocol started at absolute time `t` under the
(fixed) signal `f`. With `g` the indicator of a set of answers this is the probability that the
answer lies in that set. -/
noncomputable def acc (f : ℝ → ℝ) (g : α → ENNReal) : GTree α → ℝ → ENNReal
  | stop a, _ => g a
  | coin next, t => ∫⁻ y, acc f g (next y) t ∂coinLaw
  | exp e next, t => ∫⁻ y, acc f g (next y) (t + e.dur) ∂(e.outcome t f)

/-- Every experiment is admissible for squeezing bound `z` and ends by time `S` (the protocol only
accesses the signal on `[0, S]`). -/
def Valid (z S : ℝ) : GTree α → ℝ → Prop
  | stop _, _ => True
  | coin next, t => ∀ y, Valid z S (next y) t
  | exp e next, t => e.ValidSq z ∧ t + e.dur ≤ S ∧ ∀ y, Valid z S (next y) (t + e.dur)

/-- The learner's adaptive choices are measurable functions of the observed outcomes. -/
inductive Meas : GTree α → Prop
  | stop (a : α) : Meas (GTree.stop a)
  | coin (next : E2 → GTree α) : (∀ y, Meas (next y)) →
      (∀ (f : ℝ → ℝ) (g : α → ENNReal) (t : ℝ), Measurable fun y => (next y).acc f g t) →
      Meas (GTree.coin next)
  | exp (e : GaussExp) (next : E2 → GTree α) : (∀ y, Meas (next y)) →
      (∀ (f : ℝ → ℝ) (g : α → ENNReal) (t : ℝ), Measurable fun y => (next y).acc f g t) →
      Meas (GTree.exp e next)

end GTree

/-- `G` is a Gaussian protocol with squeezing bounded by `z` and sensing time (access window
`[0, S]`) for the signal family `sig` (Definitions 11, 12): admissible experiments within
`[0, S]`, measurable adaptive choices, and success probabilities measurable in the coefficients. -/
def IsGaussProtocol {α : Type} (z S : ℝ) (sig : (ℕ → ℝ) → ℝ → ℝ) (G : GTree α) : Prop :=
  G.Valid z S 0 ∧ G.Meas ∧ ∀ g : α → ENNReal, Measurable fun m => G.acc (sig m) g 0

/-- Probability that the protocol's answer lies in `good` when the coefficient sequence has law
`law` (signal `sig m`). -/
noncomputable def success {α : Type} (G : GTree α) (sig : (ℕ → ℝ) → ℝ → ℝ)
    (law : Measure (ℕ → ℝ)) (good : Set α) : ENNReal :=
  ∫⁻ m, G.acc (sig m) (good.indicator 1) 0 ∂law

/-- `G` solves the CV Learning Parity problem (Problem 14): for every hidden `s ∈ {0,1}^T` it
outputs `s̃ = s` with probability at least `2/3`. -/
def Solves14 (T : ℕ) (sig : (ℕ → ℝ) → ℝ → ℝ) (G : GTree (Fin T → Bool)) : Prop :=
  ∀ s : Fin T → Bool, (2 / 3 : ENNReal) ≤ success G sig (blockSignal T (parityLaw T s)) {s}

/-- `G` solves Problem 17 (partially revealed information). The answer is a decision rule applied
after the reveal: `a s̄ = true` means "`s = s̄`", `false` means "`s = 0`". The referee draws `s̄`
uniformly among non-zero strings and `s ∈ {0, s̄}` with probability `1/2` each. -/
def Solves17 (T : ℕ) (sig : (ℕ → ℝ) → ℝ → ℝ) (G : GTree ((Fin T → Bool) → Bool)) : Prop :=
  (2 / 3 : ENNReal) ≤ avgNonzero (T := T) fun sbar =>
    (1 / 2 : ENNReal) *
      (success G sig (blockSignal T (parityLaw T (zeroStr T))) {a | a sbar = false} +
        success G sig (blockSignal T (parityLaw T sbar)) {a | a sbar = true})

/-- `G` solves the CV Hypothesis Testing problem (Problem 19) between `p` (answer `false`) and
`q` (answer `true`): it is correct with probability at least `2/3` under each hypothesis. -/
def Solves19 (T : ℕ) (sig : (ℕ → ℝ) → ℝ → ℝ) (p q : PMF (Fin T → Bool)) (G : GTree Bool) :
    Prop :=
  (2 / 3 : ENNReal) ≤ success G sig (blockSignal T (htLaw p)) {false} ∧
    (2 / 3 : ENNReal) ≤ success G sig (blockSignal T (htLaw q)) {true}

/-- `G` solves Problem 56 for the revealed string `s̄`: `s ∈ {0, s̄}` with probability `1/2` each,
and `G` (which may depend on `s̄`) decides `s = s̄` (`true`) or `s = 0` (`false`) correctly with
probability at least `2/3`. -/
def Solves56 (T : ℕ) (sig : (ℕ → ℝ) → ℝ → ℝ) (sbar : Fin T → Bool) (G : GTree Bool) : Prop :=
  (2 / 3 : ENNReal) ≤ (1 / 2 : ENNReal) *
    (success G sig (blockSignal T (parityLaw T (zeroStr T))) {false} +
      success G sig (blockSignal T (parityLaw T sbar)) {true})

/-- The hypotheses of Problem 2 as a family indexed by the pattern size `T ≥ 1`: `c_T ∈ [T]`,
`c_T = O(T^{0.99})`, `p_T, q_T` with identical marginals on every set of at most `T - c_T` bits,
and `TV(p_T, q_T) = ½‖p_T - q_T‖₁ ≥ 1/poly(T)`. -/
def Problem2Family (c : ℕ → ℕ) (p q : (T : ℕ) → PMF (Fin T → Bool)) : Prop :=
  (∀ T : ℕ, 1 ≤ T → 1 ≤ c T ∧ c T ≤ T) ∧
    (∃ K : ℝ, ∀ T : ℕ, 1 ≤ T → (c T : ℝ) ≤ K * (T : ℝ) ^ (0.99 : ℝ)) ∧
    (∀ T : ℕ, 1 ≤ T → MatchingMarginals (T - c T) (p T) (q T)) ∧
    (∃ K a : ℝ, 0 < K ∧ ∀ T : ℕ, 1 ≤ T → 1 / (K * (T : ℝ) ^ a) ≤ l1Dist (p T) (q T) / 2)

end SqueezeSense


