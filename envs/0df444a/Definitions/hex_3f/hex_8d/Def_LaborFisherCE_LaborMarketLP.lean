-- Prove2me | Definitions.hex_3f.hex_8d.Def_LaborFisherCE_LaborMarketLP
-- name    : LaborFisherCE_LaborMarketLP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:07.472507+00:00
-- url     : https://prove2.me/theorems/3f8dc479-a4db-5400-8230-d82269130014
-- title:
--   (Labor Market LP) and its dual LP (6)
-- statement:
--   Let $L(i)=\{\ell: v_{i\ell}>0\}$.
--
--   **(Labor Market LP).** Minimize $\sum_i\sum_{\ell\in L(i)}(-\log v_{i\ell})\,b_{i\ell}+\sum_j\sum_\ell(\log c_{j\ell})\,e_{j\ell}$ over $b_{i\ell}\ge0$ ($\ell\in L(i)$) and $e_{j\ell}\ge0$, subject to $\sum_{\ell\in L(i)}b_{i\ell}=B_i$ for every user, $\sum_\ell e_{j\ell}=E_j$ for every worker, and $\sum_{i:\ell\in L(i)}b_{i\ell}=\sum_je_{j\ell}$ for every task. An **optimal solution** is a feasible $(b,e)$ whose objective is at most that of every feasible point.
--
--   **LP (6)** (in the variables $\tilde p=\log p$, $\tilde\beta=\log\beta$, $\tilde\alpha=\log\alpha$, all free). Maximize $\sum_iB_i\tilde\beta_i-\sum_jE_j\tilde\alpha_j$ subject to $\log v_{i\ell}+\tilde\beta_i\le\tilde p_\ell$ for $\ell\in L(i)$ and $\tilde p_\ell\le\log c_{j\ell}+\tilde\alpha_j$ for all $j,\ell$. An optimal solution is a feasible point whose objective is at least that of every feasible point.
--
--   **Formalization Note** The spending matrix has an entry for every pair $(i,\ell)$; the entries with $\ell\notin L(i)$, variables the LP does not have, are required to be $0$, so feasible sets and objectives correspond exactly. The flow constraints and optimality are stated for general cost coefficients (`FlowFeasible`, `FlowOptimal`) so the rounded LP of Section 5.2 is the same object. $\log$ is the natural logarithm.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, p. 16, Section 5.1, LP (6) and (Labor Market LP)

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

/-!
# (Labor Market LP) and its dual LP (6)

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Section 5.1 (p. 16).

With `L(i) = {ℓ | v_iℓ > 0}`:

(Labor Market LP)  minimize `Σ_i Σ_{ℓ∈L(i)} (−log v_iℓ) b_iℓ + Σ_j Σ_ℓ (log c_jℓ) e_jℓ`
over `b_iℓ ≥ 0` (`ℓ ∈ L(i)`), `e_jℓ ≥ 0`, subject to `Σ_{ℓ∈L(i)} b_iℓ = B_i`,
`Σ_ℓ e_jℓ = E_j`, `Σ_{i : ℓ∈L(i)} b_iℓ = Σ_j e_jℓ`.

LP (6), in the variables `p̃ = log p`, `β̃ = log β`, `α̃ = log α` (free reals):
maximize `Σ_i B_i β̃_i − Σ_j E_j α̃_j` subject to `log v_iℓ + β̃_i ≤ p̃_ℓ` (`ℓ ∈ L(i)`) and
`p̃_ℓ ≤ log c_jℓ + α̃_j`.

Encoding. A spending matrix `b : Fin n → Fin k → ℝ` has an entry for every pair; the entries
off `L(i)` — variables the LP does not have — are required to be `0`, so the feasible sets
correspond one-to-one and the objectives agree. The flow polytope (`FlowFeasible`) and its
optimal points (`FlowOptimal`) are stated for general cost coefficients, so that the rounded LP
of Section 5.2 is the same object with other coefficients. An optimal solution is a feasible
point whose objective is no larger (resp. no smaller) than at every feasible point.
`Real.log` is the natural logarithm; it is only applied to `v_iℓ > 0` and, under
Assumption 1, to `c_jℓ > 0`.
-/

namespace LaborFisherCE

open Finset

/-- Feasibility for the flow constraints of (Labor Market LP) with user–task support `supp`:
nonnegative spending `b` vanishing off `supp`, nonnegative earning `e`, every budget spent,
every earning requirement met, and every task's spending equal to its earning. -/
def FlowFeasible {n m k : ℕ} (supp : Fin n → Fin k → Prop) (B : Fin n → ℝ) (E : Fin m → ℝ)
    (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) : Prop :=
  (∀ i ℓ, 0 ≤ b i ℓ) ∧ (∀ i ℓ, ¬ supp i ℓ → b i ℓ = 0) ∧ (∀ j ℓ, 0 ≤ e j ℓ) ∧
    (∀ i, ∑ ℓ, b i ℓ = B i) ∧ (∀ j, ∑ ℓ, e j ℓ = E j) ∧ ∀ ℓ, ∑ i, b i ℓ = ∑ j, e j ℓ

/-- The linear objective `Σ_i Σ_ℓ a_iℓ b_iℓ + Σ_j Σ_ℓ g_jℓ e_jℓ`. -/
def flowCost {n m k : ℕ} (a : Fin n → Fin k → ℝ) (g : Fin m → Fin k → ℝ)
    (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ ℓ, a i ℓ * b i ℓ + ∑ j, ∑ ℓ, g j ℓ * e j ℓ

/-- `(b, e)` is an optimal solution of the flow LP with costs `(a, g)`: feasible, and its
objective is at most that of every feasible point. -/
def FlowOptimal {n m k : ℕ} (supp : Fin n → Fin k → Prop) (a : Fin n → Fin k → ℝ)
    (g : Fin m → Fin k → ℝ) (B : Fin n → ℝ) (E : Fin m → ℝ) (b : Fin n → Fin k → ℝ)
    (e : Fin m → Fin k → ℝ) : Prop :=
  FlowFeasible supp B E b e ∧
    ∀ b' e', FlowFeasible supp B E b' e' → flowCost a g b e ≤ flowCost a g b' e'

/-- The support `L(i) = {ℓ | v_iℓ > 0}` of user `i` (p. 16). -/
def LinearMarket.supp {n m k : ℕ} (M : LinearMarket n m k) (i : Fin n) (ℓ : Fin k) : Prop :=
  0 < M.v i ℓ

/-- Cost coefficient `−log v_iℓ` of `b_iℓ` for `ℓ ∈ L(i)` (and `0` on the absent variables). -/
noncomputable def LinearMarket.userCost {n m k : ℕ} (M : LinearMarket n m k) (i : Fin n)
    (ℓ : Fin k) : ℝ :=
  if 0 < M.v i ℓ then -Real.log (M.v i ℓ) else 0

/-- Cost coefficient `log c_jℓ` of `e_jℓ`. -/
noncomputable def LinearMarket.workerCost {n m k : ℕ} (M : LinearMarket n m k) (j : Fin m)
    (ℓ : Fin k) : ℝ :=
  Real.log (M.c j ℓ)

/-- `(b, e)` is feasible for (Labor Market LP). -/
def LinearMarket.LPFeasible {n m k : ℕ} (M : LinearMarket n m k) (b : Fin n → Fin k → ℝ)
    (e : Fin m → Fin k → ℝ) : Prop :=
  FlowFeasible M.supp M.B M.E b e

/-- `(b, e)` is an optimal solution of (Labor Market LP), p. 16. -/
def LinearMarket.LPOptimal {n m k : ℕ} (M : LinearMarket n m k) (b : Fin n → Fin k → ℝ)
    (e : Fin m → Fin k → ℝ) : Prop :=
  FlowOptimal M.supp M.userCost M.workerCost M.B M.E b e

/-- `(p̃, β̃, α̃)` is feasible for LP (6), p. 16. -/
def LinearMarket.LP6Feasible {n m k : ℕ} (M : LinearMarket n m k) (pt : Fin k → ℝ)
    (bt : Fin n → ℝ) (at' : Fin m → ℝ) : Prop :=
  (∀ i ℓ, 0 < M.v i ℓ → Real.log (M.v i ℓ) + bt i ≤ pt ℓ) ∧
    ∀ j ℓ, pt ℓ ≤ Real.log (M.c j ℓ) + at' j

/-- The objective `Σ_i B_i β̃_i − Σ_j E_j α̃_j` of LP (6). -/
def LinearMarket.LP6Objective {n m k : ℕ} (M : LinearMarket n m k) (bt : Fin n → ℝ)
    (at' : Fin m → ℝ) : ℝ :=
  ∑ i, M.B i * bt i - ∑ j, M.E j * at' j

/-- `(p̃, β̃, α̃)` is an optimal solution of LP (6): feasible, with objective at least that of
every feasible point. -/
def LinearMarket.LP6Optimal {n m k : ℕ} (M : LinearMarket n m k) (pt : Fin k → ℝ)
    (bt : Fin n → ℝ) (at' : Fin m → ℝ) : Prop :=
  M.LP6Feasible pt bt at' ∧
    ∀ pt' bt' at'', M.LP6Feasible pt' bt' at'' → M.LP6Objective bt' at'' ≤ M.LP6Objective bt at'

end LaborFisherCE


