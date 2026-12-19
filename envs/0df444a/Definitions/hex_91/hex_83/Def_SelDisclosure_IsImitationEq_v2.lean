-- Prove2me | Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
-- name    : SelDisclosure_IsImitationEq_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T17:30:34.882578+00:00
-- url     : https://prove2.me/theorems/9183bdd8-b9c0-5c60-aa4f-270e090619df
-- title:
--   Regular disclosure games, imitation equilibrium with the no-data type exempted from Definition 2.1(b), and the set of complete datasets earning at least $v$
-- statement:
--   Three definitions for the continuum disclosure game $\mathcal G(\Theta,\mathcal D,\beta_0,\{f_j\},\{G_j\})$; they add to `Def_SelDisclosure_Game`, `Def_SelDisclosure_IsImitationEq` and `Def_SelDisclosure_burden`, which are unchanged.
--
--   1. **Regular game** (`Regular`). The game is regular if (i) every state has positive prior probability, $\beta_0(\theta_j)>0$; (ii) distinct states have distinct data-generating distributions, $f_j\ne f_k$ for $j\ne k$; (iii) the density of the data mass is positive inside its support, $g_j(\mu)>0$ for $0<\mu<1$ and every $j$. The source uses these without stating them: the state space is the set of possible states, 'any nonzero measure of data fully informs the sender of the state', and $g$ is 'supported on $[0,1]$'.
--
--   2. **Imitation equilibrium** (`IsImitationEq_v2`; Definition 2.1). A perfect Bayesian equilibrium $(\sigma^*,\beta^*)$ such that (a) every type $\mu f_j$, $\mu\in[0,1]$, sends a complete dataset $\mu'f_k\in\mathcal T$ with probability one, and (b) every type $\mu f_j$ with $\mu\in(0,1]$ plays a message other than $\mu f_j$ with positive probability if $\theta_j<u_{\sigma^*}(\mu f_j)$, and reports $\mu f_j$ with probability one otherwise.
--
--   3. **Complete datasets earning at least $v$** (`frontier_v2`). The set $\{\mu f_k:\ \mu\in[0,1],\ \hat u_k(\mu)\ge v\}$. Its upper set is the set of types that can send a complete dataset earning at least $v$.
--
--   **Formalization Note.** (2) differs from `IsImitationEq` only in the range of clause (b), $\mu\in(0,1]$ instead of $\mu\in[0,1]$: the type with no data can only send the empty message, so clause (b) at $\mu=0$ forces the posterior mean at the empty message down to $\theta_1$ and hence $\hat u_j(0)=\theta_1$ for all $j$, which is incompatible with a continuous outcome. (3) replaces the upper set of the payoff frontier $\{\hat\mu_k(v)f_k\}_k$, $\hat\mu_k(v)=\min\{\mu:\hat u_k(\mu)\ge v\}$: the two upper sets coincide whenever the minima are attained, and when a minimum is not attained (possible at $\mu=0$) `frontier` of `Def_SelDisclosure_burden` uses the infimum $0$ and contains the empty message, which every type can send.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2, pp. 4–7 (PDF 5–8), Definition 2.1; Section 3.2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq

open MeasureTheory ProbabilityTheory

/-!
# Regular disclosure games, imitation equilibrium with the no-data type exempted, payoff frontier

Gao, *Inference from Selectively Disclosed Data*, arXiv:2204.07191v3, Section 2, pp. 4–7
(PDF 5–8), and Section 3.2, p. 17 (PDF 18).

Three additions to the definitions of `Def_SelDisclosure_Game`, `Def_SelDisclosure_IsImitationEq`
and `Def_SelDisclosure_burden`, which stay unchanged:

* `Regular` states the standing assumptions that the source leaves implicit;
* `IsImitationEq_v2` is `IsImitationEq` with Definition 2.1(b) required only of the types that
  hold a positive mass of data;
* `frontier_v2` is the set of complete datasets that earn at least a given payoff, used for the
  upper set `U(μ̂(v))` of the payoff frontier.
-/

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The standing assumptions that the source uses without stating them as hypotheses (Gao,
arXiv:2204.07191v3, Section 2, pp. 4–5 (PDF 5–6)):

* every state has positive prior probability, `β₀(θ_j) > 0` (the state space is the set of
  possible states);
* distinct states have distinct data-generating distributions, `f_j ≠ f_k` for `j ≠ k` ("any
  nonzero measure of data fully informs the sender of the state");
* the density of the data mass is positive inside its support: `g_j(μ) > 0` for `0 < μ < 1`
  (`g` is "supported on `[0,1]`").

Without the first and third assumptions Bayes' rule does not constrain beliefs at the datasets
of a set of types of prior mass zero, and the equilibrium outcome is not determined there;
without the second, a type of one state holds the same dataset as a type of another state, and
"plays a message other than its own dataset" no longer means "imitates another type". -/
def Regular (G : Game J D) : Prop :=
  (∀ j, 0 < G.prior j) ∧ Function.Injective G.f ∧
    ∀ j, ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < G.g j x

/-- Imitation equilibrium (Gao, arXiv:2204.07191v3, Definition 2.1, p. 7 (PDF 8)), with clause
(b) required only of the types holding a positive mass of data: a perfect Bayesian equilibrium
`(σ*, β*)` such that
(a) every type `t = (μ, j)` with `μ ∈ [0,1]` sends a complete dataset `μ' f_k ∈ 𝒯` with
probability one, and
(b) every type `t = (μ, j)` with `μ ∈ (0,1]` plays a message other than its full dataset
`μ f_j` iff `θ_j < u_σ*(t)`; otherwise it reports its full dataset with probability one.

**Formalization Note.** This differs from `IsImitationEq` only in the range of clause (b):
`μ ∈ (0,1]` instead of `μ ∈ [0,1]`. A type with `μ = 0` holds the empty dataset, whose only
sub-dataset is the empty message, so it cannot play a message other than its own dataset.
Imposed at `μ = 0`, clause (b) forces the posterior mean at the empty message down to the
lowest state `θ_1`, hence `û_j(0) = θ_1` for every `j`, which is incompatible with a continuous
outcome whenever a type with little data earns more than `θ_1`. The types with `μ = 0` have
prior mass zero. -/
def IsImitationEq_v2 (G : Game J D) (σ : Kernel (ℝ × Fin J) (D → ℝ))
    (β : (D → ℝ) → Fin J → ℝ) : Prop :=
  IsPBE G σ β ∧
  (∀ t : ℝ × Fin J, t.1 ∈ Set.Icc (0 : ℝ) 1 → σ t (completeDatasets G)ᶜ = 0) ∧
  ∀ t : ℝ × Fin J, t.1 ∈ Set.Ioc (0 : ℝ) 1 →
    (G.θ t.2 < outcomeAt G β (dataset G t) → σ t {dataset G t}ᶜ ≠ 0) ∧
    (¬ G.θ t.2 < outcomeAt G β (dataset G t) → σ t = Measure.dirac (dataset G t))

/-- The complete datasets that earn a payoff of at least `v`: the messages `μ f_k` with
`μ ∈ [0,1]` and `û_k(μ) ≥ v` (Gao, arXiv:2204.07191v3, Section 3.2, p. 17 (PDF 18)). Its upper
set `upperSet G (frontier_v2 G β v)` is the set of types that can send a complete dataset
earning at least `v`.

**Formalization Note.** The source takes the upper set `U(μ̂(v))` of the payoff frontier
`μ̂(v) = {μ̂_k(v) f_k}_k`, `μ̂_k(v) = min{μ : û_k(μ) ≥ v}`. A type can send `μ̂_k(v) f_k` iff it
can send some `μ f_k` with `û_k(μ) ≥ v`, as long as the minimum is attained; so the two upper
sets agree in that case. When the minimum is not attained (which can only happen at `μ = 0`,
e.g. for a state with an outcome that no other state produces: then `û_k(μ) = θ_k` for every
`μ > 0`), `frontier` of `Def_SelDisclosure_burden` uses the infimum `0` and contains the empty
message, which every type can send; `frontier_v2` does not. -/
def frontier_v2 (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (v : ℝ) : Set (D → ℝ) :=
  {m | ∃ k : Fin J, ∃ μ ∈ Set.Icc (0 : ℝ) 1, v ≤ uhat G β k μ ∧ m = dataset G (μ, k)}

end SelDisclosure


