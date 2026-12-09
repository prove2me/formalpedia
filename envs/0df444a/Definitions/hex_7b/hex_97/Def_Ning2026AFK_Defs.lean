-- Prove2me | Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
-- name    : Ning2026AFK_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:13:00.307605+00:00
-- url     : https://prove2.me/theorems/7b973835-01d3-5035-989e-3e3325c4ebad
-- title:
--   Zero-sumfree sequences, Davenport constant, loopless multigraphs, k-divisible subgraphs, the AFK conjecture, the sequence S
-- statement:
--   A sequence is zero-sumfree if no nonempty subsequence sums to $0$; $D(\mathbb Z_k^r)$ is the least $m$ such that every length-$m$ sequence in $(\mathbb Z/k\mathbb Z)^r$ has a nonempty zero-sum subsequence. A loopless multigraph on $n$ vertices with $m$ edges assigns each edge two distinct ends; a subgraph is a set of edges, nontrivial if nonempty and $k$-divisible if all degrees are divisible by $k$. Conjecture 1 (Alon, Friedland and Kalai) for modulus $k$: every loopless multigraph of order $n\ge3$ with more than $(k-1)n$ edges has a nontrivial $k$-divisible subgraph; also its restriction to simple bipartite graphs. $S$ is the 76-term sequence of Section 4 in $(\mathbb Z/6\mathbb Z)^{15}$.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Sections 1 to 4

import Mathlib

/-!
# Definitions for Ning (2026), *Counterexamples to the Alon–Friedland–Kalai conjecture*

Source: Bo Ning, arXiv:2612.06621v1 (2026), Sections 1 to 4.

* A sequence in an additive group indexed by a finite type is *zero-sumfree* if no nonempty
  subsequence sums to zero.
* `davenport k r` is the Davenport constant `D((ℤ/kℤ)^r)`: the least `m` such that every
  sequence of length `m` in `(ℤ/kℤ)^r` has a nonempty zero-sum subsequence (`sInf` of that set).
* A loopless multigraph on the vertices `Fin n` with `m` edges is a map `ends : Fin m → Sym2 (Fin n)`
  sending each edge to its two distinct ends; parallel edges are distinct elements of `Fin m`.
  A subgraph is a set `F` of edges; the degree of `v` in `F` is the number of edges of `F` at `v`.
  It is *nontrivial* if `F` is nonempty and *`k`-divisible* if every degree is divisible by `k`.
* For a simple graph the subgraph is a set of edges `F ⊆ G.edgeSet`, and the size of `G` is
  `G.edgeSet.ncard`; *bipartite* means `G.Colorable 2`.
* `seqS` is the 76-term sequence `S` of Section 4 in `(ℤ/6ℤ)^15`. Coordinates `0..11` are
  `e₁₁, e₁₂, e₁₃, f₁, e₂₁, e₂₂, e₂₃, f₂, e₃₁, e₃₂, e₃₃, f₃`, coordinate `12` is `F₁`,
  `13` is `F₂`, `14` is `u`. The terms are listed in the paper's order: `W₁ W₂ W₃ F₁⁴ F₂⁴`
  (with `Wᵢ = zᵢ fᵢ³ ∏ⱼ eᵢⱼ² (eᵢⱼ + fᵢ)³`), then `u - f₁ - f₂ - f₃ - F₁ - F₂`, then for
  `i = 1, 2` the terms `u + aᵢ + 3Fᵢ, u + bᵢ + 3Fᵢ, u + 2Fᵢ, u + 2Fᵢ`, then `u + a₃, u + b₃`,
  where `zᵢ = eᵢ₁ + eᵢ₂ + eᵢ₃ + 4fᵢ`, `aᵢ = eᵢ₂ - eᵢ₁ - fᵢ`, `bᵢ = eᵢ₃ - eᵢ₂ - fᵢ`.
-/

namespace Ning2026AFK

/-- No nonempty subsequence of `s` sums to zero. -/
def ZeroSumFree {ι G : Type*} [AddCommMonoid G] (s : ι → G) : Prop :=
  ∀ T : Finset ι, T.Nonempty → ∑ i ∈ T, s i ≠ 0

/-- The Davenport constant `D((ℤ/kℤ)^r)`. -/
noncomputable def davenport (k r : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ s : Fin m → (Fin r → ZMod k), ¬ ZeroSumFree s}

/-- A loopless multigraph on `Fin n` with edges `Fin m`. -/
structure LMG (n m : ℕ) where
  /-- The two ends of each edge. -/
  ends : Fin m → Sym2 (Fin n)
  /-- No loops. -/
  loopless : ∀ e, ¬ (ends e).IsDiag

/-- The degree of `v` in the subgraph with edge set `F`. -/
def LMG.deg {n m : ℕ} (G : LMG n m) (F : Finset (Fin m)) (v : Fin n) : ℕ :=
  (F.filter fun e => v ∈ G.ends e).card

/-- `G` has a nontrivial `k`-divisible subgraph. -/
def LMG.HasDivSubgraph {n m : ℕ} (G : LMG n m) (k : ℕ) : Prop :=
  ∃ F : Finset (Fin m), F.Nonempty ∧ ∀ v, k ∣ G.deg F v

/-- The simple graph `G` has a nontrivial `k`-divisible subgraph. -/
def SimpleHasDivSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 (Fin n)), (↑F : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧ F.Nonempty ∧
    ∀ v, k ∣ (F.filter fun e => v ∈ e).card

/-- Conjecture 1 (Alon, Friedland and Kalai) for the modulus `k`: every loopless multigraph of
order `n ≥ 3` with more than `(k - 1) n` edges has a nontrivial `k`-divisible subgraph. -/
def AFKMulti (k : ℕ) : Prop :=
  ∀ n m : ℕ, 3 ≤ n → (k - 1) * n < m → ∀ G : LMG n m, G.HasDivSubgraph k

/-- Conjecture 1 restricted to simple bipartite graphs. -/
def AFKBip (k : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : SimpleGraph (Fin n), G.Colorable 2 → (k - 1) * n < G.edgeSet.ncard →
    SimpleHasDivSubgraph G k

/-- The 76-term zero-sumfree sequence `S` of Section 4 in `(ℤ/6ℤ)^15`. -/
def seqS : Fin 76 → (Fin 15 → ZMod 6) :=
  ![![1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 4, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 5, 5, 1],
    ![5, 1, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1],
    ![0, 5, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1],
    ![0, 0, 0, 0, 5, 1, 0, 5, 0, 0, 0, 0, 0, 3, 1],
    ![0, 0, 0, 0, 0, 5, 1, 5, 0, 0, 0, 0, 0, 3, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 5, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 5, 0, 0, 1]]

end Ning2026AFK


