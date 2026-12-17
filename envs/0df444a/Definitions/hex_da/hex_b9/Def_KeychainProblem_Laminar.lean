-- Prove2me | Definitions.hex_da.hex_b9.Def_KeychainProblem_Laminar
-- name    : KeychainProblem_Laminar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:17.388622+00:00
-- url     : https://prove2.me/theorems/dab9c133-fb03-50c7-b3fc-08348766606a
-- title:
--   Laminar families, laminar (b-)matchings, MWLM and MWLBM (Definitions 3, 4, 19, 20)
-- statement:
--   A bipartite graph with left nodes $[a]$, right nodes $[b]$, edges $E$, rational weights $w$ (any sign), and type sets $T_j\subseteq[c]$ on the right nodes forming a **laminar family** (footnote 4: $T_i\cap T_j\in\{T_i,T_j,\emptyset\}$). Let $R(t)=\{j : t\in T_j\}$.
--
--   1. A **laminar matching** $M\subseteq E$ has at most one edge at every right node, and at most one edge between any left node and any $R(t)$ (the restatement on p. 12).
--   2. A **laminar $b$-matching** (Definition 19) allows up to $b_i$ edges between left node $i$ and each $R(t)$. Capacities are written in unary.
--   3. MWLM / MWLBM (Definitions 4, 20) maximize $w(M)$; `opt` is the maximum.
--   4. An **$(\alpha,\epsilon)$-approximation algorithm** is polynomial-time and outputs a laminar (b-)matching of weight $\ge\alpha\cdot\mathrm{OPT}-\epsilon$ on every valid instance.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, footnote 4 and Definitions 3–4 (pp. 10, 12), Definitions 19–20 (pp. 46–47)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_2c.hex_da.Def_KeychainProblem_Basic

namespace KeychainProblem

/-!
# Laminar matchings: MWLM (Definitions 3–4) and laminar b-matchings: MWLBM (Definitions 19–20)

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
footnote 4 and Definitions 3–4 (pp. 9–10), the description on p. 12, Definitions 19–20
(pp. 46–47).

A bipartite graph `G = (L ∪ R, E)` with edge weights `w` and type sets `T_j` on the right nodes
forming a laminar family; `R(t) = {j ∈ R | t ∈ T_j}`. A laminar (b-)matching has at most one
edge at every right node and, for every type `t`, at most one (at most `b_i`) edge between the
left node `i` and `R(t)`. MWLM / MWLBM ask for a maximum weight one.

**Formalization Note.**
* Left nodes `Fin a`, right nodes `Fin b`, types `Fin c`, edges a Boolean matrix `E`, weights
  rational (`w : Fin a → Fin b → ℚ`, any sign, as in Definition 4), types `T : Fin b →
  Finset (Fin c)`; MWLBM adds capacities `cap : Fin a → ℕ`.
* Laminar family (footnote 4): for all `j, j'`, `T_j ∩ T_j' ∈ {T_j, T_j', ∅}`.
* Laminar matching: Definition 3 asks that `M` restricted to every `G(t)` be a matching; we use
  the paper's own restatement (p. 12, and Definition 19 with `b ≡ 1`): every right node has at
  most one `M`-edge and every left node at most one `M`-edge into each `R(t)`. The two agree on
  right nodes with a nonempty type set (every right node of the instances built in the paper);
  for a right node with no type Definition 3 would impose nothing.
* `optMWLM`, `optMWLBM` are the largest weights of a laminar (b-)matching (a finite set,
  nonempty: the empty matching).
* `MWLMApproxAlg α ϵ A` / `MWLBMApproxAlg α ϵ A`: `A` is polynomial-time and outputs on every
  valid instance (the incidence matrix of) a laminar (b-)matching of weight `≥ α · OPT − ϵ`.
-/

/-- A family `T : ι → Finset τ` is laminar (footnote 4, p. 10). -/
def IsLaminar {ι τ : Type} [DecidableEq τ] (T : ι → Finset τ) : Prop :=
  ∀ i j, T i ∩ T j = T i ∨ T i ∩ T j = T j ∨ T i ∩ T j = ∅

/-- A Maximum Weight Laminar Matching instance (Definition 4). -/
structure MWLMInst where
  a : ℕ
  b : ℕ
  c : ℕ
  E : Fin a → Fin b → Bool
  w : Fin a → Fin b → ℚ
  T : Fin b → Finset (Fin c)

namespace MWLMInst

/-- The type sets form a laminar family. -/
def Valid (J : MWLMInst) : Prop :=
  IsLaminar J.T

/-- A laminar matching (Definition 3, as restated on p. 12). -/
def IsLaminarMatching (J : MWLMInst) (M : Finset (Fin J.a × Fin J.b)) : Prop :=
  (∀ e ∈ M, J.E e.1 e.2 = true) ∧
    (∀ j, (M.filter (fun e => e.2 = j)).card ≤ 1) ∧
    (∀ i (t : Fin J.c), (M.filter (fun e => e.1 = i ∧ t ∈ J.T e.2)).card ≤ 1)

/-- The weight `w(M) = Σ_{(i,j) ∈ M} w_{i,j}`. -/
def weight (J : MWLMInst) (M : Finset (Fin J.a × Fin J.b)) : ℝ :=
  ∑ e ∈ M, (J.w e.1 e.2 : ℝ)

/-- The maximum weight of a laminar matching. -/
noncomputable def opt (J : MWLMInst) : ℝ :=
  sSup {r : ℝ | ∃ M, J.IsLaminarMatching M ∧ J.weight M = r}

/-- Code of an MWLM instance (sizes in unary, edge and type incidence matrices, weights). -/
def code (J : MWLMInst) : Code :=
  .list [unary J.a, unary J.b, unary J.c, boolMatCode J.E, ratMatCode J.w,
    boolMatCode (fun j t => decide (t ∈ J.T j))]

end MWLMInst

/-- A Maximum Weight Laminar b-Matching instance (Definitions 19–20). -/
structure MWLBMInst where
  a : ℕ
  b : ℕ
  c : ℕ
  E : Fin a → Fin b → Bool
  w : Fin a → Fin b → ℚ
  T : Fin b → Finset (Fin c)
  cap : Fin a → ℕ

namespace MWLBMInst

/-- The type sets form a laminar family. -/
def Valid (J : MWLBMInst) : Prop :=
  IsLaminar J.T

/-- A laminar b-matching (Definition 19). -/
def IsLaminarBMatching (J : MWLBMInst) (M : Finset (Fin J.a × Fin J.b)) : Prop :=
  (∀ e ∈ M, J.E e.1 e.2 = true) ∧
    (∀ j, (M.filter (fun e => e.2 = j)).card ≤ 1) ∧
    (∀ i (t : Fin J.c), (M.filter (fun e => e.1 = i ∧ t ∈ J.T e.2)).card ≤ J.cap i)

/-- The weight `ŵ(M) = Σ_{(i,j) ∈ M} ŵ_{i,j}`. -/
def weight (J : MWLBMInst) (M : Finset (Fin J.a × Fin J.b)) : ℝ :=
  ∑ e ∈ M, (J.w e.1 e.2 : ℝ)

/-- The maximum weight of a laminar b-matching (Definition 20). -/
noncomputable def opt (J : MWLBMInst) : ℝ :=
  sSup {r : ℝ | ∃ M, J.IsLaminarBMatching M ∧ J.weight M = r}

/-- Code of an MWLBM instance (capacities in unary). -/
def code (J : MWLBMInst) : Code :=
  .list [unary J.a, unary J.b, unary J.c, boolMatCode J.E, ratMatCode J.w,
    boolMatCode (fun j t => decide (t ∈ J.T j)), .list (List.ofFn (fun i => unary (J.cap i)))]

end MWLBMInst

/-- `A` is a polynomial-time `(α, ϵ)`-approximation algorithm for MWLM. -/
def MWLMApproxAlg (α ϵ : ℝ) (A : List Bool → List Bool) : Prop :=
  PolyTime A ∧ ∀ J : MWLMInst, J.Valid →
    ∃ M, J.IsLaminarMatching M ∧ A J.code.enc = (edgeSetCode M).enc ∧
      α * J.opt - ϵ ≤ J.weight M

/-- `A` is a polynomial-time `(α, ϵ)`-approximation algorithm for MWLBM. -/
def MWLBMApproxAlg (α ϵ : ℝ) (A : List Bool → List Bool) : Prop :=
  PolyTime A ∧ ∀ J : MWLBMInst, J.Valid →
    ∃ M, J.IsLaminarBMatching M ∧ A J.code.enc = (edgeSetCode M).enc ∧
      α * J.opt - ϵ ≤ J.weight M

end KeychainProblem


