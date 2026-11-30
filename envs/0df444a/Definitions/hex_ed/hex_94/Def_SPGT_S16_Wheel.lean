-- Prove2me | Definitions.hex_ed.hex_94.Def_SPGT_S16_Wheel
-- name    : SPGT_S16_Wheel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:40:26.542022+00:00
-- url     : https://prove2.me/theorems/ed94f120-ede3-5736-8893-d4377f2ab7b2
-- title:
--   Wheels and wheel-parity (CRST §16)
-- statement:
--   Wheels and wheel-parity (Chudnovsky–Robertson–Seymour–Thomas, *The strong perfect graph theorem*, §16).
--
--   Let $C$ be a hole of a graph $G$, listed cyclically as $p_0,p_1,\dots,p_{n-1}$ (indices mod $n$), and let $X\subseteq V(G)$.
--
--   1. The rim edge at position $k$ is **$X$-complete** if both $p_k$ and $p_{k+1}$ are $X$-complete (adjacent to every vertex of $X$).
--   2. For a position $i$ and $d\ge 0$, $\mathrm{arc}_X(i,d)$ is the number of $X$-complete edges among the $d$ consecutive rim edges $p_ip_{i+1},\dots,p_{i+d-1}p_{i+d}$.
--   3. A **wheel** $(C,Y)$ consists of a hole $C$ of length at least six and a nonempty anticonnected set $Y$ disjoint from $V(C)$ such that $C$ has two disjoint $Y$-complete edges. $C$ is the rim and $Y$ the hub.
--   4. Two vertices $u,w$ of the rim have the **same wheel-parity** if one of the two paths of the rim joining them contains an even number of $Y$-complete edges; otherwise they have **opposite wheel-parity**.
--
--   These notions are used in CRST §16 to show that a Berge graph in $F_6$ containing an odd wheel admits a balanced skew partition.
--
--   **Formalization Note.** Positions on the rim are natural numbers read modulo the length of the list; the position of a vertex is `List.idxOf`. The rim path from $u$ to $w$ in the forward direction has $(\mathrm{idx}\,w-\mathrm{idx}\,u) \bmod n$ edges.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, §16, pp. 165-166

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core

namespace SPGT.S16

open StrongPerfectGraph.Main SPGT

variable {V : Type*}

/-- The rim edge at position `k` of the cyclically listed hole `cl`, i.e. the edge between
`cl[k mod |cl|]` and `cl[(k+1) mod |cl|]`, is `X`-complete (both ends are `X`-complete). -/
def RimEdgeComplete (G : SimpleGraph V) (cl : List V) (X : Set V) (k : ℕ) : Prop :=
  ∀ t, t ≤ 1 → ∀ u, cyc cl k t = some u → IsCompleteTo G u X

/-- The number of `X`-complete rim edges among the `d` consecutive rim edges starting at
position `i` (the rim path `cl[i], cl[i+1], …, cl[i+d]`, indices mod `|cl|`). -/
noncomputable def arcCount (G : SimpleGraph V) (cl : List V) (X : Set V) (i d : ℕ) : ℕ :=
  @Finset.card ℕ (@Finset.filter ℕ (fun t => RimEdgeComplete G cl X (i + t))
    (Classical.decPred _) (Finset.range d))

/-- `u, w` (vertices of the rim) have the same wheel-parity: one of the two rim paths between
them contains an even number of `Y`-complete edges. -/
def SameWheelParity [DecidableEq V] (G : SimpleGraph V) (cl : List V) (Y : Set V) (u w : V) :
    Prop :=
  Even (arcCount G cl Y (cl.idxOf u) ((cl.idxOf w + cl.length - cl.idxOf u) % cl.length)) ∨
  Even (arcCount G cl Y (cl.idxOf w) ((cl.idxOf u + cl.length - cl.idxOf w) % cl.length))

/-- A wheel `(C, Y)` (CRST §16): `C` a hole of length at least six, `Y` a nonempty anticonnected
set disjoint from `C`, and two disjoint `Y`-complete edges of `C`. -/
def IsWheel (G : SimpleGraph V) (cl : List V) (Y : Set V) : Prop :=
  IsHole G cl ∧ 6 ≤ cl.length ∧ Y.Nonempty ∧ IsConnectedSet Gᶜ Y ∧ (∀ v ∈ cl, v ∉ Y) ∧
  ∃ i j : ℕ, i < cl.length ∧ j < cl.length ∧
    i ≠ j ∧ (i + 1) % cl.length ≠ j ∧ i ≠ (j + 1) % cl.length ∧
    RimEdgeComplete G cl Y i ∧ RimEdgeComplete G cl Y j

end SPGT.S16


