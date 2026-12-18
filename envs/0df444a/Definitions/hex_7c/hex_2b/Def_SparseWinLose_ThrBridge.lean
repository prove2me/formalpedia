-- Prove2me | Definitions.hex_7c.hex_2b.Def_SparseWinLose_ThrBridge
-- name    : SparseWinLose_ThrBridge
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:29.733203+00:00
-- url     : https://prove2.me/theorems/7c2b04f4-c2d9-5e48-b792-5ca54a2f2a49
-- title:
--   Polymatrix game of a threshold graph
-- statement:
--   **The polymatrix game of a threshold graph.** Let $H=(V,E)$ be a directed graph on the vertex set $V=\{0,\dots,n_0-1\}$ (self-loops allowed), given by its adjacency relation $u\to v$. The definition builds a two-action polymatrix game $\mathcal P(H)$ whose players are split into a left side and a right side, each indexed by $\{0,\dots,2n_0-1\}$:
--
--   1. for every vertex $v<n_0$ there is a left **comparator** $g_v$ and a right **value** player $v$;
--   2. for every vertex $v<n_0$ there is a left **helper comparator** $h_v$ (index $n_0+v$) and a right **helper value** $w_v$ (index $n_0+v$).
--
--   Every player has actions $\{0,1\}$; a right player's probability of action $1$ is read as the value $z_v$ of the vertex. Writing $A^{ij}_{ab}$ for the payoff of player $i$ playing $a$ against player $j$ playing $b$, the non-zero sub-games are:
--
--   * **values copy comparators:** $A^{v,g_v}$ and $A^{w_v,h_v}$ are the diagonal matrix $\mathrm{diag}(1,1)$;
--   * **in-neighbours:** if $u\to v$ and $u$ is the smallest in-neighbour of $v$, then $A^{g_v,u}$ is the anti-diagonal matrix with entries $A_{01}=A_{10}=1$; if $u\to v$ and $v$ has a smaller in-neighbour, then $A^{g_v,u}$ has the single non-zero entry $A_{01}=2$;
--   * **sources:** if $v$ has no in-neighbour, then $A^{g_v,w_v}=\mathrm{diag}(1,2)$;
--   * **helpers:** $A^{h_v,w_v}$ is the anti-diagonal matrix with $A_{01}=A_{10}=1$.
--
--   All other sub-games are zero. With this choice, for a comparator $g_v$ of a vertex with at least one in-neighbour,
--   $$
--   u_{g_v}(0)-u_{g_v}(1)=2\sum_{u\to v} z_u-1,
--   $$
--   so $g_v$ compares the in-flow of $v$ with $1/2$, exactly the test of a threshold game. The helpers form a matching-pennies pair that pins $w_v$ near $1/2$, which forces the comparator of a source to play $1$.
--
--   This game serves as the bridge from $\kappa$-threshold games (Panageas–Shein–Taherijam–Vazirani, arXiv:2610.35848, Definition 2.1), whose PPAD-hardness for degrees at most two is on the platform, to the restricted polymatrix games of Definition 5.1 of Batziou–Fearnley–Ghosh–Savani (arXiv:2602.18380v2), the starting point of the reduction to sparse win–lose bimatrix games. It replaces the PureCircuit reduction of Appendix A for a fixed approximation.
--
--   **Formalization Note** Both sides are indexed by `Fin (n0 + n0)`; indices `v < n0` are comparators/values and indices `n0 + v` are helpers. `thrPoly` is a function on `Fin (n0+n0) ⊕ Fin (n0+n0)` (left players `Sum.inl`, right players `Sum.inr`), the player format of the Theorem 2 construction `Thm2.gameA`/`Thm2.gameB`.
-- source:
--   New bridge construction for the mission 'The Complexity of Sparse Win-Lose Bimatrix Games' (Batziou, Fearnley, Ghosh, Savani, arXiv:2602.18380v2, Definition 5.1, pp. 10-11): it maps a threshold graph (Panageas-Shein-Taherijam-Vazirani, arXiv:2610.35848, Definition 2.1, p. 6) to a game of the restricted class of Definition 5.1.

import Mathlib
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix

set_option autoImplicit false

namespace SparseWinLose.Bridge

/-- Payoff `A^{g_v, u}_{a b}` of the left player `v` (a "comparator") against the right player `u`
(a "value") in the polymatrix game of a threshold graph on `n0` vertices. Players `v < n0` are the
comparators/values of the graph's vertices; players `n0 + v` are helper players. -/
def compPay (n0 : ℕ) (adj : Fin n0 → Fin n0 → Bool) (v u : Fin (n0 + n0)) (a b : Fin 2) : ℝ :=
  if hv : v.val < n0 then
    if hu : u.val < n0 then
      (if adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ = true then
        (if ∃ u' : Fin n0, u'.val < u.val ∧ adj u' ⟨v.val, hv⟩ = true then
          (if a = 0 ∧ b = 1 then 2 else 0)
         else (if a ≠ b then 1 else 0))
       else 0)
    else if u.val = n0 + v.val ∧ ∀ u' : Fin n0, adj u' ⟨v.val, hv⟩ = false then
      (if a = 0 ∧ b = 0 then 1 else if a = 1 ∧ b = 1 then 2 else 0)
    else 0
  else if u = v then (if a ≠ b then 1 else 0) else 0

/-- The two-action polymatrix game of a threshold graph: left players `Sum.inl v` are comparators,
right players `Sum.inr u` are values; value `u` copies comparator `u` (diagonal `(1, 1)`), and
comparators read values through `compPay`. -/
def thrPoly (n0 : ℕ) (adj : Fin n0 → Fin n0 → Bool) :
    Fin (n0 + n0) ⊕ Fin (n0 + n0) → Fin (n0 + n0) ⊕ Fin (n0 + n0) → Fin 2 → Fin 2 → ℝ
  | Sum.inl v, Sum.inr u, a, b => compPay n0 adj v u a b
  | Sum.inr u, Sum.inl v, a, b => if u = v then (if a = b then 1 else 0) else 0
  | Sum.inl _, Sum.inl _, _, _ => 0
  | Sum.inr _, Sum.inr _, _, _ => 0

end SparseWinLose.Bridge


