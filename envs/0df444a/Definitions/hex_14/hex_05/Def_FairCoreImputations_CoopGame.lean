-- Prove2me | Definitions.hex_14.hex_05.Def_FairCoreImputations_CoopGame
-- name    : FairCoreImputations_CoopGame
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:36:30.777671+00:00
-- url     : https://prove2.me/theorems/14054d23-9279-5d48-a64e-f89a6f991d8b
-- title:
--   Cooperative games, imputations, core, leximin imputation, nucleolus (Definition 13) and the family G_k
-- statement:
--   1. **Definitions 2–4**: a cooperative game $(N,c)$ on a finite agent set $N$ with $c:2^N\to\mathbb R$; an *imputation* is $p:N\to\mathbb R_{\ge 0}$ with $\sum_{i\in N}p_i=c(N)$; the *core* adds $p(S)\ge c(S)$ for every $S\subseteq N$.
--   2. **Lemma 3's leximin imputation**: a core imputation whose increasingly sorted profit list (all agents of $N$) is lexicographically largest over the core.
--   3. **Definition 13** (nucleolus): $\theta(p)$ lists the surpluses $p(S)-c(S)$ of the $2^{|N|}-2$ coalitions $\emptyset\subsetneq S\subsetneq N$ in non-decreasing order; the nucleolus is an imputation $p\ge 0$ whose $\theta(p)$ is lexicographically largest over all imputations. (The paper writes $V$ for $N$ here: notation slip.)
--   4. The assignment game as a cooperative game on $N=U\sqcup V$: $c(S)$ = worth of $(S\cap U, S\cap V)$; `toPayoff` turns a profit function on $U\sqcup V$ into $(u,v)$.
--   5. **$G_k$** (proof of Theorem 6): Figure 2's game, read from the page image (PDF 17) — $w(u_1,v_1)=70$, $w(u_1,v_2)=110$, $w(u_2,v_2)=100$, no edge $(u_2,v_1)$ — plus $k$ vertex-disjoint edges of weight $60$; vertices $u_1,u_2,v_1,v_2$ are indices $0,1$ of `Fin (k+2)` on each side and the added edges are $(t,t)$, $2\le t<k+2$.
--
--   **Formalization Note** The characteristic function is real-valued without a sign condition (the paper's $c:2^N\to\mathbb Q_+$ is a special case).
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Definitions 2-4 (p. 6), Lemma 3 (p. 14), Definition 13 (p. 14), Example 3 / Figure 2 and proof of Theorem 6 (pp. 15-16)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

/-!
# Cooperative games, leximin imputations, the nucleolus and the family `G_k`

Vazirani, *Fair Core Imputations for the Assignment Game*, arXiv:2402.11437v6:
Definitions 2–4 (p. 6, PDF 7), Lemma 3's leximin imputation (p. 14, PDF 15),
Definition 13 (p. 14, PDF 15), Example 3 / Figure 2 (pp. 15–16, PDF 16–17) and the family
`G_k` of the proof of Theorem 6 (p. 16, PDF 17).

**Formalization Note.**
* A cooperative game `(N, c)` is a finite type `N` of agents and a characteristic function
  `c : Finset N → ℝ`; the paper's `c : 2^N → ℚ₊` is a special case (real values, no sign
  condition: a declared generalization).
* An imputation is `p : N → ℝ` with `p ≥ 0` (the paper's `p : N → ℚ₊`) and `∑ p = c(N)`
  (Definition 3); the core adds `p(S) ≥ c(S)` for every coalition `S` (Definition 4).
* Lemma 3's leximin imputation sorts the profits of **all** agents of `N` increasingly and is
  lexicographically largest over the core.
* Definition 13 writes `p : V → ℝ₊` and `2^{|V|} − 2` coalitions with `V` standing for the agent
  set `N` (notation slip). `θ(p)` lists the surpluses `p(S) − c(S)` of the coalitions
  `∅ ⊂ S ⊂ N` in non-decreasing order; the nucleolus lexicographically maximizes `θ` over **all**
  imputations (not only core ones).
* The assignment game as a cooperative game on `N = U ⊕ V`: `c(S) = worth a (S ∩ U) (S ∩ V)`.
* `exampleGame k` is `G_k`: Figure 2's graph (read from the page image, PDF 17) on
  `u₁ = 0, u₂ = 1` and `v₁ = 0, v₂ = 1` with `w(u₁,v₁) = 70`, `w(u₁,v₂) = 110`,
  `w(u₂,v₂) = 100` and no edge `(u₂, v₁)`, plus `k` vertex-disjoint edges `(t, t)`,
  `2 ≤ t < k + 2`, of weight `60`.
-/

open Finset AssignmentGame.CoreLP

/-- Definition 3: an imputation of `(N, c)`: nonnegative profits summing to `c(N)`. -/
def IsImputation {N : Type*} [Fintype N] (c : Finset N → ℝ) (p : N → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = c Finset.univ

/-- Definition 4: the core of `(N, c)`. -/
def gameCore {N : Type*} [Fintype N] (c : Finset N → ℝ) : Set (N → ℝ) :=
  {p | IsImputation c p ∧ ∀ S : Finset N, c S ≤ ∑ i ∈ S, p i}

/-- The profits of all agents of `N` under `p`, sorted increasingly. -/
noncomputable def sortedProfits {N : Type*} [Fintype N] (p : N → ℝ) : List ℝ :=
  ((Finset.univ : Finset N).val.map p).sort (· ≤ ·)

/-- Lemma 3 (p. 14, PDF 15): a leximin (core) imputation of `(N, c)`: a core imputation whose
increasingly sorted profit list is lexicographically largest over the core. -/
def IsLeximinImputation {N : Type*} [Fintype N] (c : Finset N → ℝ) (p : N → ℝ) : Prop :=
  p ∈ gameCore c ∧ ∀ q ∈ gameCore c, ¬ List.Lex (· < ·) (sortedProfits p) (sortedProfits q)

/-- Definition 13: `θ(p)`, the surpluses `p(S) − c(S)` of the `2^{|N|} − 2` coalitions
`∅ ⊂ S ⊂ N`, sorted in non-decreasing order. -/
noncomputable def surplusVector {N : Type*} [Fintype N] (c : Finset N → ℝ) (p : N → ℝ) :
    List ℝ :=
  open Classical in
  ((Finset.univ.filter (fun S : Finset N => S.Nonempty ∧ S ≠ Finset.univ)).val.map
      (fun S => ∑ i ∈ S, p i - c S)).sort (· ≤ ·)

/-- Definition 13: `p` is the nucleolus of `(N, c)`: an imputation whose `θ(p)` is
lexicographically largest among all imputations. -/
def IsNucleolus {N : Type*} [Fintype N] (c : Finset N → ℝ) (p : N → ℝ) : Prop :=
  IsImputation c p ∧ ∀ q, IsImputation c q → ¬ List.Lex (· < ·) (surplusVector c p) (surplusVector c q)

/-- The characteristic function of the assignment game on `N = U ⊕ V` (Section 3.1). -/
noncomputable def assignmentCharFn {U V : Type*} [Fintype U] [Fintype V]
    (a : U → V → ℝ) (S : Finset (U ⊕ V)) : ℝ :=
  worth a S.toLeft S.toRight

/-- A profit function on `U ⊕ V` as a payoff pair `(u, v)`. -/
def toPayoff {U V : Type*} (p : U ⊕ V → ℝ) : Payoff U V := (p ∘ Sum.inl, p ∘ Sum.inr)

/-- The game `G_k` of the proof of Theorem 6: Figure 2 (`u₁ = 0`, `u₂ = 1`, `v₁ = 0`, `v₂ = 1`;
`w(u₁,v₁) = 70`, `w(u₁,v₂) = 110`, `w(u₂,v₂) = 100`) plus the `k` disjoint edges `(t, t)`,
`2 ≤ t < k + 2`, of weight `60`; all other pairs are non-edges (weight `0`). -/
def exampleGame (k : ℕ) : Fin (k + 2) → Fin (k + 2) → ℝ := fun i j =>
  if i.val = 0 ∧ j.val = 0 then 70
  else if i.val = 0 ∧ j.val = 1 then 110
  else if i.val = 1 ∧ j.val = 1 then 100
  else if 2 ≤ i.val ∧ i.val = j.val then 60
  else 0

end FairCoreImputations


