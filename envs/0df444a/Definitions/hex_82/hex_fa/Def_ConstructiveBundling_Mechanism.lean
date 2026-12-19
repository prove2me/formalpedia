-- Prove2me | Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
-- name    : ConstructiveBundling_Mechanism
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:44.913529+00:00
-- url     : https://prove2.me/theorems/82fa7ec3-f0a5-5862-b694-f9f017d1d52e
-- title:
--   Mechanisms, (IC), (IR), revenue, optimal mechanisms and (minimal) optimal menus of (MP)
-- statement:
--   A direct mechanism is a measurable $(a,p) : T \to \Delta(B) \times \mathbb R$. It is **(IC)** if $v(a(t),t) - p(t) \ge v(a(t'),t) - p(t')$ for all $t, t' \in T$ and **(IR)** if $v(a(t),t) - p(t) \ge 0$ for all $t$. An **optimal mechanism** maximizes $E[p(t)] = \int_{\underline t}^{\overline t} p f$ over all IC and IR mechanisms (problem (1), equivalently (MP)). A menu $M \in 2^B$ is **optimal** if some optimal mechanism has $a(t) \in M$ (a deterministic bundle of $M$) for every $t$, and **minimal optimal** if no $M' \subsetneq M$ is optimal.
--
--   **Formalization Note** Mechanisms are measurable functions on $\mathbb R$ with $a(t) \in \Delta(B)$ on $T$. For an IC and IR mechanism $p$ is bounded on $T$, so its expected revenue is a genuine integral.
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, §2, p. 6 (PDF p. 8)

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- A **direct mechanism** (arXiv:2502.07863v4, §2, p. 6): a measurable mapping
`(a, p) : T → ∆(B) × ℝ`; `a(t)` is the stochastic bundle assigned to type `t` and `p(t)` its payment.

**Formalization Note** `a` and `p` are functions on `ℝ`, measurable, with `a(t) ∈ ∆(B)` for
`t ∈ T`; their values outside `T` play no role (every measurable mechanism on `T` extends to one on
`ℝ`). -/
def IsMechanism {n : ℕ} (tlo thi : ℝ) (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ) : Prop :=
  Measurable a ∧ Measurable p ∧ ∀ t ∈ typeSpace tlo thi, a t ∈ stdSimplex ℝ (Bundle n)

/-- **(IC)** (arXiv:2502.07863v4, §2, p. 6): `v(a(t), t) − p(t) ≥ v(a(t′), t) − p(t′)` for all
`t, t′ ∈ T`. -/
def IsIC {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ) :
    Prop :=
  ∀ t ∈ typeSpace tlo thi, ∀ t' ∈ typeSpace tlo thi,
    lotteryValue v (a t') t - p t' ≤ lotteryValue v (a t) t - p t

/-- **(IR)** (arXiv:2502.07863v4, §2, p. 6): `v(a(t), t) − p(t) ≥ v(∅, t) := 0` for all `t ∈ T`. -/
def IsIR {n : ℕ} (tlo thi : ℝ) (v : Bundle n → ℝ → ℝ) (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ) :
    Prop :=
  ∀ t ∈ typeSpace tlo thi, 0 ≤ lotteryValue v (a t) t - p t

/-- The monopolist's expected revenue `E[p(t)] = ∫_{t̲}^{t̄} p(t) f(t) dt` (arXiv:2502.07863v4,
problem (1), p. 6).

**Formalization Note** For an IC and IR mechanism, `p` is bounded on `T` (IR bounds it above by
`max_b |v(b, t)|`, IC then bounds it below), so with measurability the integral is a genuine
(finite) integral. -/
noncomputable def revenue (tlo thi : ℝ) (f : ℝ → ℝ) (p : ℝ → ℝ) : ℝ :=
  ∫ t in tlo..thi, p t * f t

/-- An **optimal mechanism** (arXiv:2502.07863v4, problem (1)/(MP), p. 6): a measurable IC and IR
(stochastic) mechanism whose expected revenue is at least that of every measurable IC and IR
stochastic mechanism. (Problem (MP) is problem (1) with the objective rewritten by the envelope
theorem; it has the same solutions.) -/
def IsOptimalMechanism {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ) : Prop :=
  (IsMechanism tlo thi a p ∧ IsIC tlo thi v a p ∧ IsIR tlo thi v a p) ∧
    ∀ (a' : ℝ → Bundle n → ℝ) (p' : ℝ → ℝ),
      IsMechanism tlo thi a' p' → IsIC tlo thi v a' p' → IsIR tlo thi v a' p' →
        revenue tlo thi f p' ≤ revenue tlo thi f p

/-- An **optimal menu** of problem (MP) (arXiv:2502.07863v4, §2, p. 6): a menu `M ∈ 2^B` is optimal
if there exists an optimal mechanism `(a, p)` such that for any `t`, `a(t) ∈ M` (so `a(t)` is the
point mass on a bundle of `M`; optimal menus exist only when an optimal mechanism is
deterministic). -/
def IsOptimalMenuMP {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (M : Finset (Bundle n)) : Prop :=
  ∃ (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ), IsOptimalMechanism tlo thi f v a p ∧
    ∀ t ∈ typeSpace tlo thi, ∃ b ∈ M, a t = pointMass b

/-- A **minimal optimal menu** of problem (MP) (arXiv:2502.07863v4, §2, p. 6): an optimal menu `M`
such that no menu `M′ ⊊ M` is optimal. -/
def IsMinimalOptimalMenuMP {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (M : Finset (Bundle n)) : Prop :=
  IsOptimalMenuMP tlo thi f v M ∧ ∀ M' : Finset (Bundle n), M' ⊂ M → ¬ IsOptimalMenuMP tlo thi f v M'

end ConstructiveBundling


