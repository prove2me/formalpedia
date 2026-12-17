-- Prove2me | Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game
-- name    : SparseWinLose_Thm2Game
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:27:52.419656+00:00
-- url     : https://prove2.me/theorems/133ba6ba-3d09-5c5b-a924-cea6c9311fd1
-- title:
--   The $\{0,1,2,8\}$-valued game of the proof of Theorem 2
-- statement:
--   From a two-action polymatrix game $G$ whose players are $n$ left players and $n$ right players, the $(3n+2)\times(3n+2)$ bimatrix game $(A,B)$ with $K=8$, $N=2n+2$: action $2i+t$ is the primary action $(i,t)$ (index $i$), action $2n+r$ is the secondary action with index $n+r$.
--
--   - Both primary: $A_{(i,s),(j,t)}=A^{ij}_{st}$ (left player $i$'s payoff from right player $j$), $B_{(i,s),(j,t)}=B^{ij}_{st}$ (right player $j$'s payoff from left player $i$).
--   - Otherwise, with row index $i$ and column index $j$: $A=K$ if the row action is secondary, the column action primary and $(j-i)\bmod N=n+1$, $A=1$ if $(j-i)\bmod N=n+1$ otherwise, else $0$; $B=K$ if the row action is primary, the column action secondary and $(j-i)\bmod N=n+2$, $B=1$ if $(j-i)\bmod N=n+2$ otherwise, else $0$.
--
--   Also: $x_i$ (probability of index $i$), and the bit strategies $p_i=x_{i1}/x_i$ ($0$ when $x_i=0$; the paper leaves it arbitrary), giving the polymatrix profile $(p,q)$.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, proof of Theorem 2, pp. 12–14 (PDF 14–16), Table 2

import Mathlib

set_option autoImplicit false

namespace SparseWinLose

namespace Thm2

open scoped BigOperators

/-- The **index** of an action of Theorem 2's game (arXiv:2602.18380v2, proof of Theorem 2,
p. 12 (PDF 14)). The `3n + 2` actions are numbered `0, …, 3n+1`: action `2i + t` (`i < n`, `t < 2`)
is the primary action `(i, t)`, with primary index `i`; action `2n + r` (`r < n + 2`) is the
secondary action with secondary index `n + r` ("{i + n | i ∈ [n + 2]}"). Indices range over
`[N]`, `N = 2n + 2`. -/
def idx (n α : ℕ) : ℕ := if α < 2 * n then α / 2 else α - n

/-- **The row player's payoff matrix `A` of Theorem 2's game** (arXiv:2602.18380v2, proof of
Theorem 2, pp. 12–13 (PDF 14–15), Table 2), built from a two-action polymatrix game `G` whose
players are `Fin n ⊕ Fin n` (left players `inl i`, right players `inr j`); `K = 8`, `N = 2n + 2`.
* both players primary, `(i, s)` and `(j, t)`: `A_{(i,s),(j,t)} = A^{ij}_{st}`, the payoff of left
  player `i` from right player `j`, i.e. `G (inl i) (inr j) s t`;
* otherwise, with row index `i` and column index `j`: `A = K` if the row action is secondary, the
  column action primary and `mod(j − i, N) = n + 1`; `A = 1` if `mod(j − i, N) = n + 1` in the other
  cases; `A = 0` otherwise.

**Formalization Note** Actions are `Fin (3n + 2)` numbered as in `idx`; `mod` is `Int.emod`. -/
def gameA (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ) :
    Fin (3 * n + 2) → Fin (3 * n + 2) → ℝ := fun α β =>
  if h : α.val < 2 * n ∧ β.val < 2 * n then
    G (Sum.inl ⟨α.val / 2, by omega⟩) (Sum.inr ⟨β.val / 2, by omega⟩)
      ⟨α.val % 2, by omega⟩ ⟨β.val % 2, by omega⟩
  else if ((idx n β.val : ℤ) - (idx n α.val : ℤ)) % (2 * (n : ℤ) + 2) = (n : ℤ) + 1 then
    (if 2 * n ≤ α.val ∧ β.val < 2 * n then 8 else 1)
  else 0

/-- **The column player's payoff matrix `B` of Theorem 2's game** (arXiv:2602.18380v2, proof of
Theorem 2, pp. 12–13 (PDF 14–15)); `K = 8`, `N = 2n + 2`.
* both players primary, `(i, s)` and `(j, t)`: `B_{(i,s),(j,t)} = B^{ij}_{st}`, the payoff of right
  player `j` (playing `t`) from left player `i` (playing `s`), i.e. `G (inr j) (inl i) t s`;
* otherwise: `B = K` if the row action is primary, the column action secondary and
  `mod(j − i, N) = n + 2`; `B = 1` if `mod(j − i, N) = n + 2` in the other cases; `B = 0`
  otherwise. -/
def gameB (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ) :
    Fin (3 * n + 2) → Fin (3 * n + 2) → ℝ := fun α β =>
  if h : α.val < 2 * n ∧ β.val < 2 * n then
    G (Sum.inr ⟨β.val / 2, by omega⟩) (Sum.inl ⟨α.val / 2, by omega⟩)
      ⟨β.val % 2, by omega⟩ ⟨α.val % 2, by omega⟩
  else if ((idx n β.val : ℤ) - (idx n α.val : ℤ)) % (2 * (n : ℤ) + 2) = (n : ℤ) + 2 then
    (if α.val < 2 * n ∧ 2 * n ≤ β.val then 8 else 1)
  else 0

/-- The probability `x_i` a mixed strategy `x` of Theorem 2's game puts on index `i`
(arXiv:2602.18380v2, "Analysis", p. 14 (PDF 16)): `x_i = x_{i0} + x_{i1}` for a primary index
`i < n`, the probability of the secondary action with index `i` for `n ≤ i < N`. -/
def idxProb (n : ℕ) (x : Fin (3 * n + 2) → ℝ) (i : ℕ) : ℝ :=
  ∑ α : Fin (3 * n + 2), if idx n α.val = i then x α else 0

/-- The **bit strategy** of polymatrix player `i` read off `x` (arXiv:2602.18380v2, "Analysis",
p. 14 (PDF 16)): `p_i = x_{i1} / x_i`, and the mixed strategy `(1 − p_i, p_i)` on `{0, 1}`.

**Formalization Note** The paper leaves `p_i` arbitrary when `x_i = 0`; Lean's `x_{i1} / 0 = 0`
makes it `0` there (Lemma 2 shows `x_i > 0` in every ε-WSNE it considers). -/
noncomputable def bitStrat (n : ℕ) (x : Fin (3 * n + 2) → ℝ) (i : Fin n) : Fin 2 → ℝ :=
  ![1 - x ⟨2 * i.val + 1, by omega⟩ / idxProb n x i.val,
    x ⟨2 * i.val + 1, by omega⟩ / idxProb n x i.val]

/-- The profile `(p, q)` of the polymatrix game `G` (players `Fin n ⊕ Fin n`) read off an
ε-WSNE `(x, y)` of Theorem 2's game: left player `i` uses `bitStrat n x i`, right player `j` uses
`bitStrat n y j` (arXiv:2602.18380v2, p. 14 (PDF 16)). -/
noncomputable def polyProfile (n : ℕ) (x y : Fin (3 * n + 2) → ℝ) : Fin n ⊕ Fin n → Fin 2 → ℝ :=
  Sum.elim (bitStrat n x) (bitStrat n y)

end Thm2

end SparseWinLose


