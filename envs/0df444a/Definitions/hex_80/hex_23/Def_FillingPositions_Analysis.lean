-- Prove2me | Definitions.hex_80.hex_23.Def_FillingPositions_Analysis
-- name    : FillingPositions_Analysis
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:29.227918+00:00
-- url     : https://prove2.me/theorems/8023a339-1847-5070-9186-2dfa4b50b308
-- title:
--   Allocation probability, binding IC, filling all positions, scaled IC, multipliers and the budget set
-- statement:
--   For a direct mechanism $a$:
--
--   1. **Allocation probability** $P(\theta_i)=\sum_{k=i}^{N-1}a(x_k;\theta_i)$ (p. 21).
--   2. IC$_{i,j}$ **binds** if it holds with equality.
--   3. **Filling all positions is infeasible** if no feasible $a$ has $s_k(a)=g(x_k)$ for all $k$ (p. 21).
--   4. $V$ is **strictly increasing** if $s\le s'$, $s\ne s'$ in $\mathbb R^N_+$ imply $V(s)<V(s')$.
--   5. The **scaled IC expression** $(\mathrm{IC}_{i,j})=\sum_{k\ge i}(k-i)\big(a(x_k;\theta_i)-a(x_k;\theta_j)\big)$ (the IC slack times $N-1$, p. 29).
--   6. The **multipliers** $\lambda_{i,i+1}=f(\theta_{i+1})/F(\theta_{i+1})$ for $0\le i\le N-2$; $\lambda_{i,j}=f(\theta_j)\big(\tfrac1{F(\theta_{i-1})}-\tfrac2{F(\theta_i)}+\tfrac1{F(\theta_{i+1})}\big)$ for $j<i$, $1\le i\le N-2$; $\lambda_{i,j}=0$ otherwise.
--   7. The **budget set** (Proposition 1; the feasible allocation vectors of Proposition 8): $s\in\mathbb R^N_+$, $s_k\le g(x_k)$, $\sum_k s_k/F(x_k)\le D$; without capacities ($g\equiv\infty$, Corollary 3) only $s\ge0$ and the budget constraint remain.
--   8. $V_k(s)=\partial V/\partial s_k(s)$.
--
--   **Formalization Note** The printed $\lambda_{i,j}$ for $i=N-1$ needs $F(\theta_N)$, which does not exist; $(\mathrm{IC}_{N-1,j})$ is identically $0$, so $\lambda_{N-1,j}$ is set to $0$ (boundary repair). "Strictly increasing" is not defined in print and is read as strict monotonicity for the componentwise order on $\mathbb R^N_+$.
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Section 4, p. 21; Appendix A.2, p. 29; Proposition 1, p. 18; Proposition 8, p. 47

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model

namespace FillingPositions

/-!
# Objects of the analysis: allocation probability, filling all positions, scaled IC
# expressions and their multipliers, the budget set, strict monotonicity, partial derivatives

Honarvar, Krysta and Tang, *Filling Positions Without Transfers*, arXiv:2602.10428v1,
Section 4 (p. 21), Appendix A.2 (p. 29), Proposition 1 (p. 18), Proposition 8 (p. 47).

* `P(θ_i) := Σ_{k=i}^{N−1} a(x_k; θ_i)` (p. 21).
* IC_{i,j} *binds* if it holds with equality (p. 21).
* Filling all positions is infeasible if no feasible direct mechanism `a` has
  `s_k(a) = g(x_k)` for all `k` (p. 21).
* The scaled IC expression (p. 29, fn 25): `(IC_{i,j}) := Σ_{k ≥ i} (k − i)(a(x_k; θ_i) − a(x_k; θ_j))`,
  i.e. the IC slack multiplied by `N − 1`.
* The multipliers (p. 29): `λ_{i,i+1} := f(θ_{i+1})/F(θ_{i+1})` for `0 ≤ i ≤ N−2`;
  `λ_{i,j} := f(θ_j)(1/F(θ_{i−1}) − 2/F(θ_i) + 1/F(θ_{i+1}))` for `j < i`; `0` otherwise.
* The budget set of Proposition 1 (p. 18) — the "feasible allocation vectors" of Proposition 8
  (p. 47): `s ∈ ℝ^N_+`, `s_k ≤ g(x_k)`, `Σ_k s_k / F(x_k) ≤ D`.

**Formalization Note.**
* The printed `λ_{i,j}` for `i = N − 1`, `j < i`, needs `F(θ_N)`, and there is no `θ_N`. The
  expression `(IC_{N−1,j})` is identically `0` (every term has `k − (N−1) = 0`), so the
  multiplier on it is immaterial; `icMultiplier` sets it to `0` (downward multipliers only for
  `1 ≤ i ≤ N − 2`). This is a boundary-convention repair.
* "`V` strictly increasing" is not defined in the paper: it is read as strict monotonicity on
  `ℝ^N_+` for the componentwise order (`s ≤ s'`, `s ≠ s'` ⇒ `V s < V s'`).
* `V_k(s)` (Proposition 8, Corollary 3) is the partial derivative `fderiv ℝ V s (Pi.single k 1)`.
-/

open Finset

/-- The allocation probability `P(θ_i) = Σ_{k=i}^{N−1} a(x_k; θ_i)` (p. 21). -/
def allocProb {N : ℕ} (a : Mechanism N) (i : Fin N) : ℝ :=
  ∑ k ∈ Ici i, a i k

/-- Filling all positions is infeasible (p. 21): no feasible direct mechanism fills every
position to capacity. -/
def FillingAllInfeasible {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) : Prop :=
  ¬ ∃ a : Mechanism N, IsFeasible f g D a ∧ ∀ k, acceptedMass f D a k = g k

/-- `V` is strictly increasing on `ℝ^N_+` for the componentwise order. -/
def StrictlyIncreasingOnOrthant {N : ℕ} (V : (Fin N → ℝ) → ℝ) : Prop :=
  ∀ s s' : Fin N → ℝ, s ∈ nonnegOrthant N → s' ∈ nonnegOrthant N → s ≤ s' → s ≠ s' →
    V s < V s'

/-- IC_{i,j} binds (p. 21): its two sides are equal,
`Σ_{k ≥ i} (x_k − θ_i) a(x_k; θ_i) = Σ_{k ≥ i} (x_k − θ_i) a(x_k; θ_j)`. -/
def ICBinds {N : ℕ} (a : Mechanism N) (i j : Fin N) : Prop :=
  ∑ k ∈ Ici i, (gridPt N k - gridPt N i) * a i k = ∑ k ∈ Ici i, (gridPt N k - gridPt N i) * a j k

/-- The scaled IC expression `(IC_{i,j}) = Σ_{k ≥ i} (k − i)(a(x_k; θ_i) − a(x_k; θ_j))`
(p. 29, fn 25): the IC_{i,j} slack times `N − 1`. -/
def scaledIC {N : ℕ} (a : Mechanism N) (i j : Fin N) : ℝ :=
  ∑ k ∈ Ici i, ((k : ℝ) - (i : ℝ)) * (a i k - a j k)

/-- The multipliers `λ_{i,j}` of Appendix A.2 (p. 29): `f(θ_j)/F(θ_j)` if `j = i + 1`;
`f(θ_j)(1/F(θ_{i−1}) − 2/F(θ_i) + 1/F(θ_{i+1}))` if `j < i` and `1 ≤ i ≤ N − 2`; `0` otherwise
(boundary repair at `i = N − 1`, see the note). -/
noncomputable def icMultiplier {N : ℕ} (f : Fin N → ℝ) (i j : Fin N) : ℝ :=
  if (j : ℕ) = (i : ℕ) + 1 then f j / cdf f j
  else if j < i ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 ≤ N then
    f j * (1 / cdf f ((i : ℕ) - 1) - 2 / cdf f i + 1 / cdf f ((i : ℕ) + 1))
  else 0

/-- The budget set of Proposition 1 (p. 18): `s ∈ ℝ^N_+` with `s_k ≤ g(x_k)` for all `k` and
`Σ_k s_k / F(x_k) ≤ D` — the feasible allocation vectors of Proposition 8 (p. 47). -/
def budgetSet {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) : Set (Fin N → ℝ) :=
  {s | (∀ k, 0 ≤ s k) ∧ (∀ k, s k ≤ g k) ∧ ∑ k, s k / cdf f k ≤ D}

/-- The budget set without capacities (`g ≡ ∞`, Corollary 3, p. 48): `s ∈ ℝ^N_+` with
`Σ_k s_k / F(x_k) ≤ D`. -/
def budgetSetUncapped {N : ℕ} (f : Fin N → ℝ) (D : ℝ) : Set (Fin N → ℝ) :=
  {s | (∀ k, 0 ≤ s k) ∧ ∑ k, s k / cdf f k ≤ D}

/-- The partial derivative `V_k(s) = ∂V/∂s_k (s)` (p. 47). -/
noncomputable def partialDeriv {N : ℕ} (V : (Fin N → ℝ) → ℝ) (s : Fin N → ℝ) (k : Fin N) : ℝ :=
  fderiv ℝ V s (Pi.single k 1)

end FillingPositions


