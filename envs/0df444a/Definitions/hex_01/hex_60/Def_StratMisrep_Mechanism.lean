-- Prove2me | Definitions.hex_01.hex_60.Def_StratMisrep_Mechanism
-- name    : StratMisrep_Mechanism
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:00.379066+00:00
-- url     : https://prove2.me/theorems/0160cbd4-3766-5cbf-811c-a4fe5dd974ce
-- title:
--   Direct non-coordination mechanisms, interim allocation and utility, (IC), implementability
-- statement:
--   The principal has $k$ identical items and $n > k$ agents; $X = \{x \in [0,1]^n : \sum_i x_i \le k\}$ is the set of feasible allocations. Agent $i$ with type $\theta_i$ producing signal $s_i \in \mathbb R_+$ and receiving the item with probability $x_i$ has utility $u_i = x_i - \eta (s_i - \theta_i)^+$.
--
--   A direct non-coordination mechanism $(\tilde s, y)$ consists of signal recommendations $\tilde s_i : \Theta \to \mathbb R_+$ (each depending only on the agent's own type) and an allocation rule $y : \mathbb R_+^n \to X$. The type profile has law $F^n$ (the types are i.i.d. from the common distribution $F$ of the symmetric environment, a `ValueDist`). Its interim allocation and utility are
--   $$Q_i(\theta_i) = E_{\theta_{-i}}[y_i(\tilde s_i(\theta_i), \tilde s_{-i}(\theta_{-i}))], \qquad U_i(\theta_i) = Q_i(\theta_i) - \eta (\tilde s_i(\theta_i) - \theta_i)^+ .$$
--   It is incentive compatible (IC) if for every $i$ and all types $\theta_i, \theta_i'$, $U_i(\theta_i) \ge E_{\theta_{-i}}[y_i(\tilde s_i(\theta_i'), \tilde s_{-i}(\theta_{-i}))] - \eta(\tilde s_i(\theta_i') - \theta_i)^+$. A profile $(\mathbf Q, \mathbf U)$ is implementable by a non-coordination mechanism if some IC mechanism has exactly these interim allocations and utilities for every agent and every type.
--
--   **Formalization Note** Recommendations and the allocation rule are measurable (so the expectations are defined); the allocation rule is $X$-valued on every signal profile. The expectation over $\theta_{-i}$ (i.i.d. $F$) is the integral over the profile law with coordinate $i$ replaced.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Section 2, pp. 7–8 (Mechanisms; Interim approach; (consistency), (IC))

import Mathlib
import Definitions.hex_61.hex_0e.Def_CHMSPricing_SpmMatroid_ValueDist

namespace StratMisrep

open MeasureTheory

/-- The law `Fⁿ` of a type profile `θ = (θ₁, …, θₙ)`: the types are drawn independently from the
common type distribution `F` (arXiv:2603.04173v1, Section 2, pp. 7 and 9, symmetric environment). -/
noncomputable def profileLaw (D : CHMSPricing.SpmMatroid.ValueDist) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => D.law)

/-- The set of **feasible allocations** `X = {x ∈ [0,1]ⁿ : Σᵢ xᵢ ≤ k}` (arXiv:2603.04173v1,
Section 2, p. 7). -/
def AllocSet (n k : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i ≤ (k : ℝ)}

/-- A **direct non-coordination mechanism** `(s̃, y)` with `n` agents (arXiv:2603.04173v1,
Section 2, pp. 7–8): each agent's signal recommendation `s̃ᵢ : Θ → S = ℝ₊` depends only on his
own type, and the allocation rule `y : Sⁿ → X` maps the observed signal profile to an
allocation. -/
structure Mechanism (n : ℕ) where
  /-- the recommendation `s̃ᵢ(θᵢ)` -/
  sig : Fin n → ℝ → ℝ
  /-- the allocation rule `y(s)` -/
  alloc : (Fin n → ℝ) → Fin n → ℝ

namespace Mechanism

variable {n : ℕ}

/-- Well-formedness of a direct non-coordination mechanism for `k` items: the recommendations
are measurable and take values in `S = ℝ₊` on `Θ`, and the allocation rule is measurable with
values in `X`.

**Formalization Note** The allocation rule is required to be `X`-valued on every signal profile
(its values off `ℝ₊ⁿ` are never used). Recommendations are deterministic functions of the own
type, as in the definition on p. 8. -/
def IsNonCoord (D : CHMSPricing.SpmMatroid.ValueDist) (k : ℕ) (M : Mechanism n) : Prop :=
  (∀ i, Measurable (M.sig i)) ∧ (∀ i, ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ M.sig i θ) ∧
    Measurable M.alloc ∧ ∀ s, M.alloc s ∈ AllocSet n k

/-- `E_{θ₋ᵢ}[yᵢ(s̃ᵢ(θ′), s̃₋ᵢ(θ₋ᵢ))]`: agent `i`'s expected allocation when he produces the
signal recommended to type `θ′` and the others follow their recommendations, `θ₋ᵢ` i.i.d. `F`.

**Formalization Note** The expectation over `θ₋ᵢ` is written as an integral over the whole
profile `θ ∼ Fⁿ` with coordinate `i` replaced by `θ′` (the `i`-th draw is integrated out against
a probability measure). -/
noncomputable def expAlloc (D : CHMSPricing.SpmMatroid.ValueDist) (M : Mechanism n) (i : Fin n) (θ' : ℝ) : ℝ :=
  ∫ θ, M.alloc (fun j => M.sig j (Function.update θ i θ' j)) i ∂(profileLaw D n)

/-- Agent `i`'s expected utility `E_{θ₋ᵢ}[uᵢ(yᵢ(s̃ᵢ(θ′), s̃₋ᵢ(θ₋ᵢ)), s̃ᵢ(θ′), θᵢ)]` when his type
is `θᵢ` and he produces the signal `s̃ᵢ(θ′)`, with `uᵢ(x, s, θ) = x − η·(s − θ)⁺`. -/
noncomputable def devUtil (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (M : Mechanism n) (i : Fin n) (θi θ' : ℝ) : ℝ :=
  M.expAlloc D i θ' - η * max (M.sig i θ' - θi) 0

/-- The **interim allocation** `Qᵢ(θᵢ) = E_{θ₋ᵢ}[yᵢ(s̃ᵢ(θᵢ), s̃₋ᵢ(θ₋ᵢ))]` (consistency, p. 8). -/
noncomputable def interimAlloc (D : CHMSPricing.SpmMatroid.ValueDist) (M : Mechanism n) (i : Fin n) (θi : ℝ) : ℝ :=
  M.expAlloc D i θi

/-- The **interim utility** `Uᵢ(θᵢ) = E_{θ₋ᵢ}[uᵢ(yᵢ(s̃ᵢ(θᵢ), s̃₋ᵢ(θ₋ᵢ)), s̃ᵢ(θᵢ), θᵢ)]` (p. 8). -/
noncomputable def interimUtil (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (M : Mechanism n) (i : Fin n) (θi : ℝ) : ℝ :=
  M.devUtil D η i θi θi

/-- **Incentive compatibility (IC)** of a direct mechanism (p. 8): for every agent `i` and all
types `θᵢ, θ′ᵢ ∈ Θ`, `Uᵢ(θᵢ) ≥ E_{θ₋ᵢ}[uᵢ(yᵢ(s̃ᵢ(θ′ᵢ), s̃₋ᵢ(θ₋ᵢ)), s̃ᵢ(θ′ᵢ), θᵢ)]`. -/
def IsIC (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (M : Mechanism n) : Prop :=
  ∀ i, ∀ θi ∈ Set.Icc D.lo D.hi, ∀ θ' ∈ Set.Icc D.lo D.hi,
    M.devUtil D η i θi θ' ≤ M.interimUtil D η i θi

end Mechanism

/-- **Implementability** (p. 8): the interim allocation–utility profile `(𝐐, 𝐔)` is implementable
by a non-coordination mechanism when some IC direct non-coordination mechanism for `k` items has
interim allocation `Qᵢ(θᵢ)` and interim utility `Uᵢ(θᵢ)` for every agent `i` and every type
`θᵢ ∈ Θ`. -/
def Implementable (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (k : ℕ) {n : ℕ} (Q U : Fin n → ℝ → ℝ) : Prop :=
  ∃ M : Mechanism n, M.IsNonCoord D k ∧ M.IsIC D η ∧
    ∀ i, ∀ θ ∈ Set.Icc D.lo D.hi, M.interimAlloc D i θ = Q i θ ∧ M.interimUtil D η i θ = U i θ

end StratMisrep


