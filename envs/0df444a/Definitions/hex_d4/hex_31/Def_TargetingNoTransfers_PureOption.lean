-- Prove2me | Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
-- name    : TargetingNoTransfers_PureOption
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:40:30.053609+00:00
-- url     : https://prove2.me/theorems/d4312ca6-0a6a-5817-bd37-7309ea412ddb
-- title:
--   Pure option mechanism (Definition 1), the order $\succ_i$ (Definition 2), $\theta^0$, regions $\Gamma_i$, $U_{\mathrm{pure}}$ and $\theta^*$
-- statement:
--   1. **Pure option mechanism** (Definition 1): $x$ with pure options $q\in\mathbb R^N_{++}$ such that every $\theta\in\Gamma$ receives $x(\theta)=q_ie_i$ for some $i\in\arg\max_j\theta_jq_j$, and $\int_\Gamma x\,dG=s$ (components integrable).
--   2. **"The pure option mechanism is optimal"**: a pure option mechanism exists and every pure option mechanism solves Problem 1.
--   3. **Order** (Definition 2): for $\theta_i,\theta'_i>0$, $\theta\succ_i\theta'$ iff $\theta_k/\theta_i\le\theta'_k/\theta'_i$ for all $k\ne i$.
--   4. $\theta^0_i=(1/q_i)/\sum_k(1/q_k)$ and $\Gamma_i=\{\theta\in\Gamma:\theta\succ_i\theta^0\}$ (Fact 2); $U_{\mathrm{pure}}(\theta)=\max_i\theta_iq_i$.
--   5. **Chosen-good component** $\theta^*(\theta)=\theta_i$ for the preferred pure option $i$ of $\theta$.
--
--   **Formalization Note** On indifference boundaries the paper allows any measurable tie-breaking for $\theta^*$; ties are broken towards the lowest index, and the rent measure gives these boundaries zero mass (p. 35). By Fact 1 the pure option mechanism exists and is unique up to ties on a $G$-null set, and every tie-breaking is feasible with the same welfare.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Definition 1, p. 11; Definition 2 and Fact 2, p. 12; chosen-good component, p. 15

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1
import Definitions.hex_02.hex_db.Def_TargetingNoTransfers_Primitives

open MeasureTheory

namespace TargetingNoTransfers

/-!
# The pure option mechanism, the order `≻_i`, the regions `Γ_i` and `θ*`

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: Definition 1 (p. 11),
Definition 2 and Fact 2 (`θ⁰`, `Γ_i`, p. 12), `U_pure` (p. 34; `U_q(θ) = max_i θ_i q_i`,
Lemma 5, p. 44) and the chosen-good component `θ*` (p. 15).

**Formalization Note.**
* `IsPureOptionMech G s q x` is Definition 1 with the type law `G`: `q ∈ ℝ^N_{++}`, every
  `θ ∈ Γ` receives `q_i e_i` for some `i ∈ argmax_j θ_j q_j` (any tie-breaking), and
  `∫_Γ x dG = s` (each component integrable).
* "The pure option mechanism is optimal" (`PureIsOptimal P`): a pure option mechanism exists
  and every pure option mechanism solves Problem 1. By Fact 1 the mechanism exists and is unique
  up to a `G`-null set of ties, and every tie-breaking is feasible with the same objective, so
  this is the paper's phrase; theorems that refer to the mechanism's `q` take a pure option
  mechanism `(q, x)` as a hypothesis instead.
* `closerTo i θ θ'` is `θ ≻_i θ'` (Definition 2): `θ_i, θ'_i > 0` and `θ_k/θ_i ≤ θ'_k/θ'_i` for
  all `k ≠ i`. It is reflexive (non-strict).
* `theta0 q` is `θ⁰`, `region q i` is `Γ_i = {θ ∈ Γ : θ ≻_i θ⁰}` (closed).
* `thetaStar q θ` is `θ*(θ)`: `θ_i` for the pure option `i` that `θ` prefers. On indifference
  boundaries the paper allows any measurable tie-breaking; this definition breaks ties towards
  the lowest index (measurable). The rent measure gives those boundaries zero mass (p. 35).
-/

/-- Definition 1: `x` is a pure option mechanism with pure options `q ∈ ℝ^N_{++}`. -/
def IsPureOptionMech {N : ℕ} (G : Measure (Pt N)) (s q : Pt N) (x : Pt N → Pt N) : Prop :=
  (∀ i, 0 < q i) ∧
    (∀ θ ∈ simplex N, ∃ i, (∀ j, θ j * q j ≤ θ i * q i) ∧ x θ = q i • basisVec i) ∧
    ∀ i, Integrable (fun θ => x θ i) G ∧ ∫ θ, x θ i ∂G = s i

/-- "The pure option mechanism is optimal": it exists, and every pure option mechanism solves
Problem 1. -/
def PureIsOptimal {N : ℕ} (P : Primitives N) : Prop :=
  (∃ q x, IsPureOptionMech P.G P.s q x) ∧
    ∀ q x, IsPureOptionMech P.G P.s q x → IsOptimal1 P.G P.lam P.s x

/-- Definition 2: `θ ≻_i θ'` (`θ` is closer to the vertex `e_i` than `θ'`). -/
def closerTo {N : ℕ} (i : Fin N) (θ θ' : Pt N) : Prop :=
  0 < θ i ∧ 0 < θ' i ∧ ∀ k, k ≠ i → θ k / θ i ≤ θ' k / θ' i

/-- Fact 2: the type `θ⁰` indifferent among all pure options. -/
noncomputable def theta0 {N : ℕ} (q : Pt N) : Pt N := mk (fun i => (1 / q i) / ∑ k, 1 / q k)

/-- Fact 2: the region `Γ_i = {θ ∈ Γ : θ ≻_i θ⁰}`. -/
def region {N : ℕ} (q : Pt N) (i : Fin N) : Set (Pt N) :=
  {θ | θ ∈ simplex N ∧ closerTo i θ (theta0 q)}

/-- The indirect utility of the pure option mechanism, `U_pure(θ) = max_i θ_i q_i`. -/
noncomputable def Upure {N : ℕ} (q : Pt N) (θ : Pt N) : ℝ := ⨆ i, θ i * q i

/-- The chosen-good component `θ*(θ) = θ_i` for the preferred pure option `i` (lowest index on
ties). -/
noncomputable def thetaStar {N : ℕ} (q : Pt N) (θ : Pt N) : ℝ := by
  classical
  exact
    if h : (Finset.univ.filter (fun i : Fin N => ∀ j, θ j * q j ≤ θ i * q i)).Nonempty then
      θ ((Finset.univ.filter (fun i : Fin N => ∀ j, θ j * q j ≤ θ i * q i)).min' h)
    else 0

end TargetingNoTransfers


