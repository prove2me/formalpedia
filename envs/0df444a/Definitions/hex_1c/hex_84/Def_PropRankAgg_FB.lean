-- Prove2me | Definitions.hex_1c.hex_84.Def_PropRankAgg_FB
-- name    : PropRankAgg_FB
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:56.429636+00:00
-- url     : https://prove2.me/theorems/1c845c4e-0a30-5446-8212-6f4f3b0c99ef
-- title:
--   The Flow-adjusting Borda rule: networks $G_{x^*}$, budgets, runs with any maximum flow, and ratio-minimizing runs
-- statement:
--   Budgets and picks are as in PSB ($x^* \in \arg\max_{x \in X_i} U(b_i, x, X_i)$, any tie-breaking). The network $G_{x^*}$ has the source $s$, a vertex $v_\succ$ for every $\succ \in \mathcal R$, a vertex $v_y$ for every $y \in X_i \setminus \{x^*\}$ and the sink $t$; edges $s \to v_\succ$ of capacity $b_i(\succ)$, $v_\succ \to v_y$ of unbounded capacity whenever $x^* \succ y$, and $v_y \to t$ of capacity $1$. With a maximum flow $f$, $b_{i+1}(\succ) = b_i(\succ) - f(s, v_\succ)$. A run may use any maximum flow; the rule of p. 16 (an *FB\* run*) uses a maximum flow minimizing $\max_{\succ} f(s, v_\succ)/(b_i(\succ) u(\succ, x^*, X_i))$ with $0/0 = 0$.
--
--   **Formalization Note** Runs are relations on the output and the per-round flows. Candidate vertices outside $X_i \setminus \{x^*\}$ exist but are isolated. Ratio-minimizing maximum flows exist in every round (the maximum flows form a nonempty compact polytope).
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, §5, pp. 15–16 (PDF 16–17)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility
import Definitions.hex_ce.hex_b0.Def_PropRankAgg_FlowNetwork

open ManipPotential

namespace PropRankAgg

/-- The vertices of the flow networks `G_{x*}` used by the Flow-adjusting Borda rule
(arXiv:2508.16177v2, §5, p. 15, PDF 16): the source `s`, a ranking vertex `v_≻` for every ranking
`≻ ∈ ℛ`, candidate vertices `v_y`, and the sink `t`. -/
inductive FBVertex (m : ℕ) where
  | source : FBVertex m
  | rank : Ranking m → FBVertex m
  | cand : Fin m → FBVertex m
  | sink : FBVertex m
  deriving DecidableEq, Fintype

/-- The **flow network `G_{x*}`** of the Flow-adjusting Borda rule (arXiv:2508.16177v2, §5, p. 15,
PDF 16), for budgets `b`, the chosen candidate `x* = x` and the remaining candidates `X = X_i`:
* an edge `s → v_≻` of capacity `b(≻)` for every ranking `≻ ∈ ℛ`;
* an edge `v_≻ → v_y` of unbounded capacity for every `≻ ∈ ℛ` and `y ∈ X \ {x*}` with `x* ≻ y`;
* an edge `v_y → t` of capacity `1` for every `y ∈ X \ {x*}`.

**Formalization Note** `FBVertex m` has a candidate vertex for every `y ∈ C`; those with
`y ∉ X \ {x*}` carry no edge, so they are isolated, every flow vanishes on them, and they change no
flow or flow value. -/
def fbNetwork {m : ℕ} (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m)) :
    FlowNetwork (FBVertex m) where
  source := .source
  sink := .sink
  edge := fun u v =>
    match u, v with
    | .source, .rank _ => True
    | .rank p, .cand y => y ∈ X ∧ y ≠ x ∧ p.Prefers x y
    | .cand y, .sink => y ∈ X ∧ y ≠ x
    | _, _ => False
  cap := fun u v =>
    match u, v with
    | .source, .rank p => ((b p : ℝ) : WithTop ℝ)
    | .rank _, .cand _ => ⊤
    | .cand _, .sink => ((1 : ℝ) : WithTop ℝ)
    | _, _ => ((0 : ℝ) : WithTop ℝ)

/-- The **budgets of the Flow-adjusting Borda rule** (arXiv:2508.16177v2, §5, pp. 15–16, PDF 16–17)
given the flows `flows k` chosen in the rounds: `fbBudget R flows k` is the paper's `b_{k+1}`, with
`b₁(≻) = R(≻) · C(m,2)` and `b_{i+1}(≻) = b_i(≻) - f_i(s, v_≻)` (`i = k + 1`). -/
noncomputable def fbBudget {m : ℕ} (R : Ranking m → ℝ) (flows : ℕ → FBVertex m → FBVertex m → ℝ) :
    ℕ → Ranking m → ℝ
  | 0 => fun p => R p * (m.choose 2 : ℝ)
  | k + 1 => fun p => fbBudget R flows k p - flows k .source (.rank p)

/-- A **run of the Flow-adjusting Borda rule** (FB) on `R` with output `▷ = o` and flows
`flows` (arXiv:2508.16177v2, §5, pp. 15–16): in every round `i = k + 1 ∈ {1, …, m}`,
* the candidate `x* = x_i` placed at position `i` maximizes `U(b_i, x, X_i)` over `x ∈ X_i` (ties
  broken arbitrarily), and
* `flows k` is a maximum flow in `G_{x*}` built from `b_i`, `x*` and `X_i`; the budgets are then
  updated by `b_{i+1}(≻) = b_i(≻) - f_i(s, v_≻)`.

Here *any* maximum flow may be chosen in each round (the paper notes that Theorem 5.5 holds
"regardless of the exact maximum flow chosen"); `IsFBStarRun` adds the paper's ratio-minimizing
choice.

**Formalization Note** The rule is a relation over the output and the flows, so statements hold for
every tie-breaking and every admissible choice of flows. Flows of rounds `k ≥ m` are not
constrained and never used. -/
def IsFBRun {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) : Prop :=
  ∀ (k : ℕ) (h : k < m),
    (∀ y ∈ laterCands o k,
      borda (fbBudget R flows k) y (laterCands o k) ≤
        borda (fbBudget R flows k) (o.symm ⟨k, h⟩) (laterCands o k)) ∧
    (fbNetwork (fbBudget R flows k) (o.symm ⟨k, h⟩) (laterCands o k)).IsMaxFlow (flows k)

/-- The **maximum cost-per-utility ratio** of a flow `f` in `G_{x*}` (arXiv:2508.16177v2, §5, p. 16,
PDF 17): `max_{≻ ∈ ℛ} f(s, v_≻) / (b_i(≻) · u(≻, x*, X_i))`, with `0/0 = 0`.

**Formalization Note** Lean's `t / 0 = 0` gives `0/0 = 0`; in a flow of `G_{x*}` a ranking with
`b_i(≻) · u(≻, x*, X_i) = 0` carries no flow (capacity `0`, or no outgoing edge), so no other
quotient by zero occurs. The maximum is over the nonempty finite set `ℛ`. -/
noncomputable def fbMaxRatio {m : ℕ} (b : Ranking m → ℝ) (x : Fin m) (X : Finset (Fin m))
    (f : FBVertex m → FBVertex m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Ranking m => f .source (.rank p) / (b p * (candUtil p x X : ℝ)))

/-- A run of the **Flow-adjusting Borda rule with ratio-minimizing flows** (arXiv:2508.16177v2, §5,
p. 16, PDF 17): an FB run in which, in every round `i = k + 1 ∈ {1, …, m}`, the chosen maximum flow
`f_i` minimizes the maximum cost-per-utility ratio `max_≻ f(s, v_≻) / (b_i(≻) u(≻, x*, X_i))` among
all maximum flows of `G_{x*}`. This is the rule as defined on p. 16 and used in Theorem 5.6.

**Formalization Note** Such a flow exists in every round: the maximum flows form a nonempty compact
polytope and the objective is a maximum of finitely many linear functions on it. -/
def IsFBStarRun {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m)
    (flows : ℕ → FBVertex m → FBVertex m → ℝ) : Prop :=
  IsFBRun R o flows ∧
    ∀ (k : ℕ) (h : k < m), ∀ g,
      (fbNetwork (fbBudget R flows k) (o.symm ⟨k, h⟩) (laterCands o k)).IsMaxFlow g →
        fbMaxRatio (fbBudget R flows k) (o.symm ⟨k, h⟩) (laterCands o k) (flows k) ≤
          fbMaxRatio (fbBudget R flows k) (o.symm ⟨k, h⟩) (laterCands o k) g

end PropRankAgg


