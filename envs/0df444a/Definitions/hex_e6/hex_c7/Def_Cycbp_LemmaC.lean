-- Prove2me | Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
-- name    : Cycbp_LemmaC
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:26:03.573346+00:00
-- url     : https://prove2.me/theorems/e6c75748-0d05-59d0-9d3e-1acd3d5bdd8e
-- title:
--   The lollipop $L_k$, middle path vertices, and a Hamiltonian cycle with short chords on $\mathrm{Fin}\,k$
-- statement:
--   This bundle provides graphs and predicates on the vertex set `Fin k` $=\{0,\dots,k-1\}$ used in the lollipop lower bound and in percolation on $k$ vertices around a cycle.
--
--   1. **`lollipop k`** $=L_k$: the path $0-1-\cdots-(k-1)$ together with the chord $\{0,2\}$; that is, $u\sim v$ iff $|u-v|=1$ or $\{u,v\}=\{0,2\}$. (In the module's notation vertex $j$ stands for $p_{j+1}$, so $L_k$ is the path $p_1\cdots p_k$ plus the chord $p_1p_3$.)
--   2. **`Mid G v`**: in a graph $G$ on `Fin k`, the neighbours of $v$ are exactly the vertices with value $v-1$ and $v+1$ (only those that exist in `Fin k`).
--   3. **`rot hk s`** $=s \bmod k$ as an element of `Fin k`, for $k>0$ and $s\in\mathbb N$.
--   4. **`Cyc hk G`**: $G$ contains the Hamiltonian cycle $0,1,\dots,k-1,0$, i.e. $(s\bmod k)\sim_G(s+1\bmod k)$ for all $s\in\mathbb N$.
--   5. **`Chord hk G s`**: $G$ contains the chord $\{s \bmod k,\ (s+2)\bmod k\}$.
--
--   According to the module header, these serve Lemma C: for odd $k\ge5$ the $C_k$-process on $L_k$ ends in the complete graph and the pair $p_{m-1}p_{m+1}$ with $m=(k+3)/2$ is not yet an edge after $(k-1)/2$ rounds, hence $\tau_k(L_k)\ge (k+1)/2$; this contributes to the lower bound in Theorem 1.2.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-! ## Lemma C0: degree-2 vertices in a graph of order exactly k -/

/-! ## The lollipop L_k on `Fin k`: vertex `j` is `p_{j+1}` -/

/-- `L_k`: the path `0 – 1 – ⋯ – (k-1)` plus the chord `0 – 2`. -/
def lollipop (k : ℕ) : SimpleGraph (Fin k) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)
  symm := ⟨fun x y h => by omega⟩
  loopless := ⟨fun x h => by omega⟩

/-- `v` is adjacent exactly to `v - 1` and `v + 1` (by value). -/
def Mid {k : ℕ} (G : SimpleGraph (Fin k)) (v : Fin k) : Prop :=
  ∀ w : Fin k, G.Adj v w ↔ (w.val + 1 = v.val ∨ v.val + 1 = w.val)

/-! ## Percolation on `k` vertices around a cycle (order k is outside Lemma 3.5; proved directly) -/

section Cycle

variable {k : ℕ}

/-- The cycle vertex `s mod k`. -/
def rot (hk : 0 < k) (s : ℕ) : Fin k := ⟨s % k, Nat.mod_lt _ hk⟩

/-- `G` contains the Hamiltonian cycle `0, 1, …, k-1, 0`. -/
def Cyc (hk : 0 < k) (G : SimpleGraph (Fin k)) : Prop := ∀ s, G.Adj (rot hk s) (rot hk (s + 1))

/-- `G` contains the chord `s, s+2` (mod k). -/
def Chord (hk : 0 < k) (G : SimpleGraph (Fin k)) (s : ℕ) : Prop :=
  G.Adj (rot hk s) (rot hk (s + 2))

end Cycle

/-! ## Lemma C assembled -/

end Cycbp


