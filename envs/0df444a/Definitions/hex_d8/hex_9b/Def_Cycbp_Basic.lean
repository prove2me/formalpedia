-- Prove2me | Definitions.hex_d8.hex_9b.Def_Cycbp_Basic
-- name    : Cycbp_Basic
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:23:41.073322+00:00
-- url     : https://prove2.me/theorems/d89b06ed-3c76-50ea-962d-91a001db3267
-- title:
--   The $C_k$-process via $k$-vertex paths: one round, the rounds $G_i$, running time, maximum running time and $r(n,k)$
-- statement:
--   This bundle sets up the path-based language for the $C_k$-bootstrap percolation process that is used throughout the Lean proof (namespace `Cycbp`).
--
--   1. **$k$-vertex paths.** For a simple graph $G$ on a vertex type $V$, a natural number $k$ and vertices $x,y$, `HasKPath G k x y` states that $G$ contains a simple path from $x$ to $y$ with exactly $k$ vertices (so $k-1$ edges).
--   2. **One round.** `step k G` is the simple graph on $V$ in which $xy$ is an edge iff it is an edge of $G$, or $x\neq y$ and `HasKPath G k x y`:
--   $$E(\mathrm{step}_k(G)) = E(G)\cup\{xy : x\neq y,\ G \text{ has an } x\text{–}y \text{ path on } k \text{ vertices}\}.$$
--   Every pair whose addition closes a copy of $C_k$ is added in the same round.
--   3. **The process.** `proc k G i` is the graph $G_i$ after $i$ rounds: $G_0=G$ and $G_{i+1}=\mathrm{step}_k(G_i)$ (the $i$-fold iterate).
--   4. **Running time.** `runTime k G` is $\tau_k(G)=\min\{i\in\mathbb N : G_i=G_{i+1}\}$, taken as the infimum of this set of natural numbers (Lean's convention gives $0$ for an empty set; the set is nonempty when $V$ is finite).
--   5. **Maximum running time.** `maxRunTime k n` is the maximum of $\tau_k(G)$ over all simple graphs $G$ on the vertex set `Fin n` $=\{0,1,\dots,n-1\}$; it plays the role of $M_{C_k}(n)$.
--   6. **The odd-case value.** `F k` $=k^2-4k+2$, computed with truncated natural-number subtraction (so it equals the integer $k^2-4k+2$ for $k\ge 4$); the docstring identifies it with the Frobenius number of $\{k-2,k\}$ for odd $k$. Then `r n k` $=\operatorname{clog}_{k-1}(n+F(k))$ (Mathlib's `Nat.clog`), the least $\rho\in\mathbb N$ with $n+F(k)\le (k-1)^{\rho}$; for $k\ge 4$ this is
--   $$r(n,k)=\left\lceil \log_{k-1}\bigl(n+k^2-4k+2\bigr)\right\rceil .$$
--   (For $k=3$ the truncation gives $F(3)=2$ rather than $-1$.)
--
--   The bundle also contains the proved lemma `HasKPath.symm`, saying that the $k$-path relation is symmetric in $x$ and $y$.
--
--   `maxRunTime` is the quantity whose value Theorem 1.2 determines, and `r` is the odd-$k$ value $\lceil\log_{k-1}(n+k^2-4k+2)\rceil$ that appears in it.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- `G` contains a simple path on exactly `k` vertices (that is, `k - 1` edges) from `x` to `y`. -/
def HasKPath (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length + 1 = k

theorem HasKPath.symm {G : SimpleGraph V} {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    HasKPath G k y x := by
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p.reverse, hp.reverse, by simpa using hl⟩

/-- One round of the C_k-bootstrap process: `xy` is an edge of `step k G` iff it is an edge of `G`,
or `x ≠ y` and `G` has a simple path on `k` vertices from `x` to `y` (so that adding `xy` completes
a copy of `C_k`). Every such pair is added in the same round. -/
def step (k : ℕ) (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ HasKPath G k x y)
  symm := ⟨fun x y h => by
    rcases h with h | ⟨hne, hp⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, hp.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.ne_of_adj h rfl
    · exact hne rfl⟩

/-- The C_k-process: `proc k G i` is the graph `G_i` after `i` rounds, `G_0 = G`. -/
def proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  (step k)^[i] G

/-- The running time τ_k(G) = min {i : G_i = G_{i+1}}. (For finite `V` the set is nonempty:
`exists_proc_stable`.) -/
noncomputable def runTime (k : ℕ) (G : SimpleGraph V) : ℕ :=
  sInf {i | proc k G i = proc k G (i + 1)}

/-- M_{C_k}(n): the maximum running time over all graphs on `n` labelled vertices. -/
noncomputable def maxRunTime (k n : ℕ) : ℕ :=
  Finset.univ.sup fun G : SimpleGraph (Fin n) => runTime k G

/-- F = F(k−2, k) = k² − 4k + 2, the Frobenius number of ⟨k−2, k⟩ for odd `k`.
(Natural-number subtraction; it is the true value for `k ≥ 4`, see `F_cast`.) -/
def F (k : ℕ) : ℕ := k ^ 2 - 4 * k + 2

/-- r(n,k) = ⌈log_{k−1}(n + F)⌉, as the least `ρ` with `n + F ≤ (k−1)^ρ` (`Nat.clog`; see `r_le_iff`).
`LogForm.lean` proves `r n k = ⌈Real.logb (k−1) (n+F)⌉₊`, the literal formula. -/
def r (n k : ℕ) : ℕ := Nat.clog (k - 1) (n + F k)

/-! ### Basic facts about the definitions -/

end Cycbp


