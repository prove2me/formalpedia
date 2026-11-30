-- Prove2me | Definitions.hex_75.hex_84.Def_SPGT_OddPrism
-- name    : SPGT_OddPrism
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:53:50.921282+00:00
-- url     : https://prove2.me/theorems/7584c474-5b9b-48c8-be37-d360205edd85
-- title:
--   Right-sequences, trajectories and optimal banisters (CRST §13)
-- statement:
--   Auxiliary notions from §13 of Chudnovsky–Robertson–Seymour–Thomas, used to handle a $B$-complete vertex with both neighbours and nonneighbours in $A$ (a 3-breaker). Throughout, $K = ((A,C,B), a_0\text{-}R_0\text{-}b_0)$ is a staircase in a graph $G$; strips, banisters, left-stars and right-stars are as in the mission-VI definitions `StrongPerfectGraph.OddPrism.*`.
--
--   1. **Right-sequence.** A sequence $x_1,\dots,x_t$ of vertices is a right-sequence if (i) the $x_i$ are distinct and $B$-complete; (ii) whenever $x_i$ is $A$-complete, some $x_h$ with $h<i$ is nonadjacent to $x_i$; (iii) whenever $x_i$ is $A$-anticomplete, there is a banister $r\text{-}R\text{-}x_i$ such that $r$ has a nonneighbour in $\{x_1,\dots,x_{i-1}\}$.
--
--   2. **Earliest nonneighbour.** For a vertex $v$ and a bound $m$, the earliest nonneighbour of $v$ among $x_1,\dots,x_m$ is the $x_h$ with $h$ minimal such that $x_h$ is nonadjacent to $v$. For $x_i$ with an earlier nonneighbour, its **predecessor** is its earliest nonneighbour among $x_1,\dots,x_{i-1}$.
--
--   3. **Trajectory.** The trajectory of $x_i$ is the sequence $w_1\text{-}\cdots\text{-}w_n$ with $n\ge 1$, $w_1=x_i$, $w_n$ having a nonneighbour in $A$, and, for $1\le j<n$, $w_j$ being $A$-complete and $w_{j+1}$ the predecessor of $w_j$. If $v$ is $A$-complete, not in $X=\{x_1,\dots,x_t\}$ and not $X$-complete, the trajectory of $v$ is $v\text{-}w_1\text{-}\cdots\text{-}w_n$, where $w_1$ is the earliest nonneighbour of $v$ in $X$ and $w_1\text{-}\cdots\text{-}w_n$ is the trajectory of $w_1$.
--
--   4. **Birth and optimal banisters.** For a left-star $a$ that is not $X$-complete, its birth is its earliest nonneighbour in $X$. For a right-star $b$, a banister $a\text{-}R\text{-}b$ is $b$-optimal if $a$ is not $X$-complete and there is no banister $a'\text{-}R'\text{-}b$ with $a'$ not $X$-complete and the birth of $a'$ earlier than the birth of $a$.
--
--   These notions drive the recursive construction of the cutset in the proof of 13.3 (via 13.1 and 13.2).
--
--   **Formalization Note.** Sequences are Lean lists, `xs[i]` being $x_{i+1}$; "earlier" compares list indices. The trajectory of an outside vertex $v$ is stored without its first vertex $v$.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 13, p. 145 (definitions of right-sequence, predecessor, trajectory, birth, b-optimal banister)

import Mathlib
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase

namespace SPGT

open StrongPerfectGraph.OddPrism

variable {V : Type*}

/-- A **right-sequence** for the staircase `K = ((A, C, B), a₀-R₀-b₀)` (CRST Annals p. 145),
listed as `xs = [x₁, …, x_t]` (`xs[i]` is `x_{i+1}`); the axioms only involve the strip:
1. `x₁, …, x_t` are distinct and `B`-complete;
2. if `xᵢ` is `A`-complete then some earlier `xₕ` is nonadjacent to `xᵢ`;
3. if `xᵢ` is `A`-anticomplete then there is a banister `r-R-xᵢ` such that `r` has a
   nonneighbour among the earlier `xₕ`. -/
def IsRightSequence (G : SimpleGraph V) (A C B : Set V) (xs : List V) : Prop :=
  xs.Nodup ∧
  (∀ x ∈ xs, ∀ b ∈ B, G.Adj x b) ∧
  (∀ (i : ℕ) (x : V), xs[i]? = some x → (∀ a ∈ A, G.Adj x a) →
    ∃ (h : ℕ) (y : V), h < i ∧ xs[h]? = some y ∧ ¬ G.Adj x y) ∧
  (∀ (i : ℕ) (x : V), xs[i]? = some x → (∀ a ∈ A, ¬ G.Adj x a) →
    ∃ (R : List V) (r : V), IsBanister G A C B R ∧ R.head? = some r ∧ R.getLast? = some x ∧
      ∃ (h : ℕ) (y : V), h < i ∧ xs[h]? = some y ∧ ¬ G.Adj r y)

/-- `xs[h]` is the **earliest nonneighbour** of `v` among `xs[0], …, xs[bound - 1]`. -/
def IsEarliestNonnbr (G : SimpleGraph V) (xs : List V) (bound : ℕ) (v : V) (h : ℕ) : Prop :=
  h < bound ∧ (∃ y, xs[h]? = some y ∧ ¬ G.Adj v y) ∧
    ∀ h' : ℕ, h' < h → ∀ y, xs[h']? = some y → G.Adj v y

/-- `ws = [w₁, …, wₙ]` is the **trajectory** of its first vertex `w₁ ∈ X` with respect to the
sequence `xs` (CRST p. 145): `n ≥ 1`, `wₙ` has a nonneighbour in `A`, and for `j < n` the vertex
`wⱼ` is `A`-complete and `w_{j+1}` is the predecessor of `wⱼ` (the earliest member of `xs`
before `wⱼ` that is nonadjacent to `wⱼ`). -/
def IsMemberTrajectory (G : SimpleGraph V) (A : Set V) (xs ws : List V) : Prop :=
  ws ≠ [] ∧ (∀ w ∈ ws, w ∈ xs) ∧
  (∀ w, ws.getLast? = some w → ∃ a ∈ A, ¬ G.Adj w a) ∧
  ∀ (j : ℕ) (w w' : V), ws[j]? = some w → ws[j + 1]? = some w' →
    (∀ a ∈ A, G.Adj w a) ∧
      ∃ (i h : ℕ), xs[i]? = some w ∧ IsEarliestNonnbr G xs i w h ∧ xs[h]? = some w'

/-- For an `A`-complete vertex `v` not in `X = {x₁, …, x_t}` and not `X`-complete, the
**trajectory** of `v` is the antipath `v-w₁-…-wₙ`, where `w₁` is the earliest nonneighbour of
`v` in `X` and `w₁-…-wₙ` is the trajectory of `w₁`; here `ws = [w₁, …, wₙ]`. -/
def IsTrajectory (G : SimpleGraph V) (A : Set V) (xs : List V) (v : V) (ws : List V) : Prop :=
  v ∉ xs ∧ (∀ a ∈ A, G.Adj v a) ∧
    ∃ (h : ℕ) (w₁ : V), IsEarliestNonnbr G xs xs.length v h ∧ xs[h]? = some w₁ ∧
      ws.head? = some w₁ ∧ IsMemberTrajectory G A xs ws

/-- A banister `a-R-b` (listed from the left-star `a` to the right-star `b`) is **`b`-optimal**
with respect to the sequence `xs` (CRST p. 145): `a` is not `X`-complete, and there is no
banister `a'-R'-b` such that `a'` is not `X`-complete and the birth of `a'` (the earliest
nonneighbour of `a'` in `X`) is earlier than the birth of `a`. -/
def IsOptimalBanister (G : SimpleGraph V) (A C B : Set V) (xs : List V) (b : V)
    (R : List V) : Prop :=
  IsBanister G A C B R ∧ R.getLast? = some b ∧
    ∃ (a : V) (h : ℕ), R.head? = some a ∧ IsEarliestNonnbr G xs xs.length a h ∧
      ¬ ∃ (R' : List V) (a' : V) (h' : ℕ), IsBanister G A C B R' ∧ R'.head? = some a' ∧
        R'.getLast? = some b ∧ IsEarliestNonnbr G xs xs.length a' h' ∧ h' < h

end SPGT


