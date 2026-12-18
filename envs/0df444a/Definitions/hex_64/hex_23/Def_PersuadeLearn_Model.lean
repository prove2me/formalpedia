-- Prove2me | Definitions.hex_64.hex_23.Def_PersuadeLearn_Model
-- name    : PersuadeLearn_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:36.964561+00:00
-- url     : https://prove2.me/theorems/6423a36b-8df3-58e8-9ca2-e9a3ed9e04de
-- title:
--   The model: horizon, weights, martingale kernels, laws of $X_t$ and the path law (§2)
-- statement:
--   The horizon is $T\in\mathbb N\cup\{\infty\}$ (`ℕ∞`), periods $t=1,\dots,T$. Admissible weights $w_t$ (utility from adoption at $t$, "a decreasing sequence" with $w_{T+1}=0$) are read as nonnegative and nonincreasing on the horizon, with $w_t\to0$ when $T=\infty$. The Markovian martingale is given by $X_1\sim\mu_1$ and kernels $\sigma_t$ (the conditional law of $X_{t+1}$ given $X_t$), mean-preserving for $t\le T-1$. $\mathrm{lawX}$ gives $\mu_t=\sigma_{t-1}\circ\cdots\circ\sigma_1\circ\mu_1$, and the path law of $(X_1,X_2,\dots)$ is Mathlib's Ionescu-Tulcea trajectory measure; coordinate $n$ of a path is $X_{n+1}$.
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2, pp. 5–6, and Section 2.2, p. 9 (PDF 5–6, 9)

import Mathlib
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Period `t` belongs to the horizon: `1 ≤ t ≤ T`, where `T ∈ ℕ` or `T = ∞` (encoded as
`T : ℕ∞`, `T = ⊤`) (arXiv:2407.13964v1, Section 2, p. 5 (PDF 5)). Periods are numbered from `1`
as in the paper. -/
def InHorizon (T : ℕ∞) (t : ℕ) : Prop := 1 ≤ t ∧ (t : ℕ∞) ≤ T

instance InHorizon.decidable (T : ℕ∞) (t : ℕ) : Decidable (InHorizon T t) := by
  unfold InHorizon; infer_instance

/-- Admissible sender weights (arXiv:2407.13964v1, Section 2, p. 6 (PDF 6)): `w_t` is the
sender's utility from adoption at time `t`, "a decreasing sequence", with `w_t − w_{t+1}` the
mass of consumers arriving at `t` and `w_{T+1} = 0`.

**Formalization Note.** Read as: `w` is nonnegative and nonincreasing on the horizon (Example 1
allows `w_2 = w_1`), and for `T = ∞` the convention `w_{T+1} = 0` becomes `w_t → 0`. Only the
values `w t` with `1 ≤ t ≤ T` are constrained; `w 0` is unused. -/
def IsAdmissibleWeights (T : ℕ∞) (w : ℕ → ℝ) : Prop :=
  (∀ t, InHorizon T t → 0 ≤ w t) ∧
  (∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T → w (t + 1) ≤ w t) ∧
  (T = ⊤ → Filter.Tendsto w Filter.atTop (nhds 0))

/-- The transition kernels `σ_1, …, σ_{T−1}` of a Markovian martingale on `[0, 1]`
(arXiv:2407.13964v1, Section 2.2, p. 9 (PDF 9)): `σ t` is the conditional law of `X_{t+1}` given
`X_t`, and the martingale property is `E_{X ∼ σ_t(x)}[X] = x` for every `t ≤ T − 1`.

**Formalization Note.** The kernels are a family `σ : ℕ → Kernel Belief Belief`; only
`σ t` with `1 ≤ t` and `t + 1 ≤ T` are used, and only for those is the mean condition imposed.
(Markovness of every `σ t` is carried as a type-class hypothesis where the path law is used;
the kernels outside the horizon never influence any quantity.) -/
def IsMartingaleKernels (T : ℕ∞) (σ : ℕ → Kernel Belief Belief) : Prop :=
  ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T → ∀ x : Belief, ∫ y, (y : ℝ) ∂(σ t x) = x

/-- The law `μ_t = σ_{t−1} ∘ ⋯ ∘ σ_1 ∘ μ_1` of `X_t` (arXiv:2407.13964v1, p. 9 (PDF 9)), for
`t ≥ 1`; `lawX μ₁ σ 0` is set to `μ₁` (unused). -/
noncomputable def lawX (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief) : ℕ → Measure Belief
  | 0 => μ₁
  | 1 => μ₁
  | (t + 2) => (lawX μ₁ σ (t + 1)).bind (σ (t + 1))

/-- The one-step kernel on histories used to build the path law: from the history
`(X_1, …, X_{n+1})`, stored as coordinates `0, …, n`, draw `X_{n+2} ∼ σ_{n+1}(X_{n+1})`. -/
noncomputable def pathKernel (σ : ℕ → Kernel Belief Belief) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → Belief) Belief :=
  (σ (n + 1)).comap (fun h => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- `pathKernel σ n` is a Markov kernel when every `σ t` is. -/
instance pathKernel.isMarkovKernel (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)]
    (n : ℕ) : IsMarkovKernel (pathKernel σ n) := by
  unfold pathKernel; infer_instance

/-- The law of the whole belief path `(X_1, X_2, …)` of the Markovian martingale with
`X_1 ∼ μ₁` and `X_{t+1} | (X_1, …, X_t) ∼ σ_t(X_t)` (arXiv:2407.13964v1, p. 9 (PDF 9)), built
with Mathlib's Ionescu-Tulcea trajectory measure. Coordinate `n` of a path is `X_{n+1}`.

**Formalization Note.** For a finite horizon `T` the coordinates beyond `X_T` are never used by
any quantity of the model, so one infinite path law serves every horizon. -/
noncomputable def pathLaw (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] : Measure (ℕ → Belief) :=
  Kernel.trajMeasure (X := fun _ => Belief) μ₁ (pathKernel σ)

/-- `X_t` read off a path: coordinate `t − 1` (for `t ≥ 1`). -/
def X (t : ℕ) (ω : ℕ → Belief) : Belief := ω (t - 1)

end PersuadeLearn


