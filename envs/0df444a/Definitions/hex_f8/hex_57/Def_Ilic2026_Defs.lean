-- Prove2me | Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
-- name    : Ilic2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T01:34:15.374862+00:00
-- url     : https://prove2.me/theorems/f857b4e4-4586-5997-b5bd-33abe84227b0
-- title:
--   Randić, harmonic and modified Randić indices; claw-free graphs; the graphs $G_{s,k}$; Zhang and Wu's conjectures
-- statement:
--   Degree $d(v)$ as the number of neighbours; $R(G)=\sum_{uv\in E}(d(u)d(v))^{-1/2}$, $H(G)=\sum_{uv\in E}2/(d(u)+d(v))$, $R'(G)=\sum_{uv\in E}1/\max\{d(u),d(v)\}$; claw-freeness; Construction 3.1 ($G_{s,k}$ and the variant $G_{s,k,m}$ with $|B_i|=m$); the function $f(n)$; Zhang and Wu's Conjectures 5, 4 and 3 as stated in Section 1 of the paper.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Section 1 and Construction 3.1

import Mathlib

/-!
# Ilić (2026): Randić index of line graphs and claw-free counterexamples

Definitions for A. Ilić, "A sharp lower bound for line graphs and counterexamples to two claw-free
Randić conjectures", arXiv:2612.04870v1 (2026).

Graphs are Mathlib `SimpleGraph`s on a finite vertex type. The order of `G : SimpleGraph V` is
`Nat.card V`; the degree `d(v)` is the number of neighbours `Nat.card (G.neighborSet v)`, which
agrees with `G.degree v` whenever a `Fintype` instance is present. The line graph `L(G)` is
Mathlib's `G.lineGraph`, a graph on the edge set `G.edgeSet`.
-/

namespace Ilic2026

open SimpleGraph

variable {V : Type*}

/-- The degree `d(v)` of `v` in `G`, as a real number (number of neighbours of `v`). -/
noncomputable def dg (G : SimpleGraph V) (v : V) : ℝ := Nat.card (G.neighborSet v)

/-- The Randić index `R(G) = ∑_{uv ∈ E(G)} 1 / √(d(u) d(v))`. -/
noncomputable def randic [Finite V] (G : SimpleGraph V) : ℝ := by
  classical
  haveI := Fintype.ofFinite V
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => 1 / Real.sqrt (dg G u * dg G v), fun u v => by simp only [mul_comm]⟩ e

/-- The harmonic index `H(G) = ∑_{uv ∈ E(G)} 2 / (d(u) + d(v))`. -/
noncomputable def harmonic [Finite V] (G : SimpleGraph V) : ℝ := by
  classical
  haveI := Fintype.ofFinite V
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => 2 / (dg G u + dg G v), fun u v => by simp only [add_comm]⟩ e

/-- The modified Randić index `R'(G) = ∑_{uv ∈ E(G)} 1 / max(d(u), d(v))`. -/
noncomputable def modRandic [Finite V] (G : SimpleGraph V) : ℝ := by
  classical
  haveI := Fintype.ofFinite V
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => 1 / max (dg G u) (dg G v), fun u v => by simp only [max_comm]⟩ e

/-- `G` is claw-free: it has no induced `K_{1,3}`, i.e. among any three distinct neighbours of a
vertex some two are adjacent. -/
def IsClawFree (G : SimpleGraph V) : Prop :=
  ∀ x a b c : V, G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-! ## The construction `G_{s,k}` (Construction 3.1) and its variant with `|B_i| = m` -/

/-- Vertices of `G_{s,k,m}`: core vertices `C_i ∋ (i, j)` (`j < k`), clique vertices
`B_i ∋ (i, j)` (`j < m`), and pendant vertices `(i, j)` (`j < m`), the pendant attached to
the clique vertex with the same label. -/
abbrev GV (s k m : ℕ) := (Fin s × Fin k) ⊕ (Fin s × Fin m) ⊕ (Fin s × Fin m)

/-- One direction of the adjacency of `G_{s,k,m}` (symmetrised by `SimpleGraph.fromRel`):
all core vertices are pairwise adjacent (the clique `C = C_1 ∪ ⋯ ∪ C_s`), every vertex of `B_i`
is adjacent to every vertex of `C_i`, the vertices of each `B_i` are pairwise adjacent, and
each vertex of `B_i` is adjacent to its own pendant vertex. -/
def gRel (s k m : ℕ) : GV s k m → GV s k m → Prop
  | .inl _, .inl _ => True
  | .inl c, .inr (.inl b) => c.1 = b.1
  | .inr (.inl b), .inr (.inl b') => b.1 = b'.1
  | .inr (.inl b), .inr (.inr p) => b = p
  | _, _ => False

/-- `G_{s,k,m}`: Construction 3.1 with cliques `B_i` of size `m`. -/
def Gskm (s k m : ℕ) : SimpleGraph (GV s k m) := SimpleGraph.fromRel (gRel s k m)

/-- `G_{s,k}` of Construction 3.1: `t = sk` core vertices split into `s` blocks of size `k`,
cliques `B_i` of size `3k`, one pendant vertex on every vertex of every `B_i`. -/
def Gsk (s k : ℕ) : SimpleGraph (GV s k (3 * k)) := Gskm s k (3 * k)

/-! ## The conjectures of Zhang and Wu (Axioms 11 (2022) 210) as stated in Ilić's Section 1 -/

/-- The function `f(n)` of Conjecture 1.3:
`f(2r+1) = (r-1)/2 + √r` and `f(2r) = (r-1)(r-2)/(2r) + (r-1)/√r + √((r-1)/r)`. -/
noncomputable def zwF (n : ℕ) : ℝ :=
  let r : ℝ := (n / 2 : ℕ)
  if n % 2 = 1 then (r - 1) / 2 + Real.sqrt r
  else (r - 1) * (r - 2) / (2 * r) + (r - 1) / Real.sqrt r + Real.sqrt ((r - 1) / r)

/-- Conjecture 1.1 (Zhang–Wu Conjecture 5): for every connected graph of order `n ≥ 3` with
minimum degree at least 2, `R(L(G)) ≥ R(G)`, with equality iff `G ≅ C_n`. -/
def ZhangWuConj5 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 3 ≤ n → G.Connected → (∀ v, 2 ≤ dg G v) →
    randic G ≤ randic G.lineGraph ∧ (randic G.lineGraph = randic G ↔ Nonempty (G ≃g cycleGraph n))

/-- Conjecture 1.2 (Zhang–Wu Conjecture 4): every connected claw-free graph of order `n ≥ 2`
satisfies `R(G) > n/4`. -/
def ZhangWuConj4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected → IsClawFree G →
    (n : ℝ) / 4 < randic G

/-- Conjecture 1.3 (Zhang–Wu Conjecture 3): every connected claw-free graph of order `n ≥ 2`
satisfies `R(G) ≥ f(n)`. -/
def ZhangWuConj3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected → IsClawFree G →
    zwF n ≤ randic G

end Ilic2026


