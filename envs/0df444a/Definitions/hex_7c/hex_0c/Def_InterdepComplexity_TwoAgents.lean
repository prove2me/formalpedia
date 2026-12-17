-- Prove2me | Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
-- name    : InterdepComplexity_TwoAgents
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:08:10.139233+00:00
-- url     : https://prove2.me/theorems/7c0ccc6e-14e0-5cb8-9bb3-1b21af6ecde9
-- title:
--   Two agents: the relation $\prec$, the conflict function $f$, conflict pairs and the conflicting-pair maxima
-- statement:
--   For $n=2$ (agents 1, 2 of the paper are `0`, `1`):
--   - **Arcs** of the constraint graph of $x_1$: $(s_1,s_2)\to(s_1',s_2)$ if $(s_1,s_1')\in\sigma_1(s_2)$, and $(s_1,s_2')\to(s_1,s_2)$ if $(s_2,s_2')\in\sigma_2(s_1)$. $a\prec b$ iff $a\ne b$ and $b$ is reachable from $a$ along one or more arcs (p. 19).
--   - **Conflict function** (p. 20): $f(u,v)=1$ if $u=v=1$, else $(uv-1)/(u+v-2)$.
--   - **Conflict pairs** (Definition 4.12), for $a\prec b$: value if $1/f(\rho_2(a),\rho_1(b))>\alpha$; cost if $f(1/\rho_2(a),1/\rho_1(b))>\alpha$; deterministic if $\min(1/\rho_2(a),1/\rho_1(b))>\alpha$.
--   - `formulaV`, `formulaC`, `formulaD`: the maximum of $1$ and the corresponding quantity over all pairs $a\prec b$ (right-hand sides of the formulas on p. 22, taken with $1$ when no pair exists).
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 4.2.2, Definition 4.12, pp. 19–22

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-!
# Two agents: the relation `≺`, the conflict function and conflict pairs

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 4.2.2 (pp. 17–22, PDF 18–23): the constraint graph and `≺` (p. 19), the conflict
function `f` (p. 20), Definition 4.12 (conflict pairs, pp. 20–21) and the right-hand sides of
the conflicting-pair formulas (proof of Theorem 1, p. 22).

**Formalization Note.**
* `n = 2`; the paper's agents 1 and 2 are `0` and `1 : Fin 2`, so `ρ_1 = ρ 0`, `ρ_2 = ρ 1`.
  An allocation is identified with `x_1` (`x_2 = 1 − x_1`).
* `arc σ a b` is an arc of the constraint graph of `x_1` (p. 17): `(s_1, s_2) → (s'_1, s_2)`
  when `(s_1, s'_1) ∈ σ_1(s_2)` (`x_1` must not decrease), and `(s_1, s'_2) → (s_1, s_2)` when
  `(s_2, s'_2) ∈ σ_2(s_1)` (`x_2` must not decrease, i.e. `x_1` must not increase).
  `Prec σ a b` (the paper's `a ≺ b`, p. 19) holds when `a ≠ b` and `b` is reachable from `a`
  along one or more arcs (`Relation.TransGen`). The paper's graph `DG(v)` with dummy vertices
  has the same reachability between profiles (p. 19).
* `conflictF u v = 1` if `u = v = 1`, and `(uv − 1)/(u + v − 2)` otherwise (p. 20).
* Conflict pairs (Definition 4.12) for `α ≥ 1` and `a ≺ b`: value `1/f(ρ_2(a), ρ_1(b)) > α`;
  cost `f(1/ρ_2(a), 1/ρ_1(b)) > α`; deterministic `min(1/ρ_2(a), 1/ρ_1(b)) > α`.
* `formulaV`, `formulaC`, `formulaD` are the right-hand sides of the three displays on p. 22,
  the maximum over all pairs `a ≺ b`, taken together with the value `1` (the paper's maximum is
  over a possibly empty set of pairs; with no pair the optimal ratio is `1`, see the theorem item).
  Each is the supremum of a finite nonempty set of reals, i.e. its maximum.
-/

/-- An arc of the constraint graph of `x_1` for two agents (p. 17, p. 19). -/
def arc {k : ℕ} (σ : SignalOrders 2 k) (a b : Profile 2 k) : Prop :=
  (∃ (r : Others 2 k 0) (t t' : Fin k), σ 0 r t t' ∧ a = join 0 t r ∧ b = join 0 t' r) ∨
  (∃ (r : Others 2 k 1) (t t' : Fin k), σ 1 r t t' ∧ a = join 1 t' r ∧ b = join 1 t r)

/-- `a ≺ b` (p. 19): `a ≠ b` and `b` is reachable from `a` by one or more arcs. -/
def Prec {k : ℕ} (σ : SignalOrders 2 k) (a b : Profile 2 k) : Prop :=
  Relation.TransGen (arc σ) a b ∧ a ≠ b

/-- The conflict function (p. 20): `f(u, v) = 1` if `u = v = 1`, else `(uv − 1)/(u + v − 2)`. -/
noncomputable def conflictF (u v : ℝ) : ℝ :=
  if u = 1 ∧ v = 1 then 1 else (u * v - 1) / (u + v - 2)

/-- Definition 4.12: `a ≺ b` form an `α`-value conflict pair. -/
def IsValueConflictPair {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) (α : ℝ)
    (a b : Profile 2 k) : Prop :=
  Prec σ a b ∧ α < 1 / conflictF (ρ 1 a) (ρ 0 b)

/-- Definition 4.12: `a ≺ b` form an `α`-cost conflict pair. -/
def IsCostConflictPair {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) (α : ℝ)
    (a b : Profile 2 k) : Prop :=
  Prec σ a b ∧ α < conflictF (1 / ρ 1 a) (1 / ρ 0 b)

/-- Definition 4.12: `a ≺ b` form an `α`-deterministic conflict pair. -/
def IsDetConflictPair {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) (α : ℝ)
    (a b : Profile 2 k) : Prop :=
  Prec σ a b ∧ α < min (1 / ρ 1 a) (1 / ρ 0 b)

/-- Right-hand side of the formula for `R*_V` (p. 22): `max(1, max_{a ≺ b} 1/f(ρ_2(a), ρ_1(b)))`. -/
noncomputable def formulaV {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) : ℝ :=
  sSup ({1} ∪ {r | ∃ a b, Prec σ a b ∧ r = 1 / conflictF (ρ 1 a) (ρ 0 b)})

/-- Right-hand side of the formula for `R*_C` (p. 22): `max(1, max_{a ≺ b} f(1/ρ_2(a), 1/ρ_1(b)))`. -/
noncomputable def formulaC {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) : ℝ :=
  sSup ({1} ∪ {r | ∃ a b, Prec σ a b ∧ r = conflictF (1 / ρ 1 a) (1 / ρ 0 b)})

/-- Right-hand side of the formula for `R*_D` (p. 22):
`max(1, max_{a ≺ b} min(1/ρ_2(a), 1/ρ_1(b)))`. -/
noncomputable def formulaD {k : ℕ} (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k) : ℝ :=
  sSup ({1} ∪ {r | ∃ a b, Prec σ a b ∧ r = min (1 / ρ 1 a) (1 / ρ 0 b)})

end InterdepComplexity


