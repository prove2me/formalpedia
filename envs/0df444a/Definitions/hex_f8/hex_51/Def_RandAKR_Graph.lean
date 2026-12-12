-- Prove2me | Definitions.hex_f8.hex_51.Def_RandAKR_Graph
-- name    : RandAKR_Graph
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T08:17:46.570166+00:00
-- url     : https://prove2.me/theorems/f85171a4-e07e-5545-ba76-3a4b75622b46
-- title:
--   Graph properties, ordinary restrictions and templates
-- statement:
--   This file sets up the objects of Sections 2–4 for simple graphs on a vertex set $V$.
--
--   A *graph property* is a function $f$ from graphs on $V$ to $\{0,1\}$ that is invariant under isomorphism. Its query complexity is that of the corresponding Boolean function on the unordered pairs of distinct vertices, which is the adjacency-query model.
--
--   1. A vertex set $S$ is *interchangeable* in a restriction if every permutation of $S$ fixing all other vertices preserves the set of free pairs and the restricted function.
--   2. An *ordinary restriction* with free vertex set $S$ has free pairs $\binom S2$ and interchangeable $S$. Its order is $|S|$.
--   3. The three *templates* on $S$ are the clique, the disjoint union of two balanced cliques, and the balanced complete bipartite graph, where balanced part sizes differ by at most one.
--   4. For $|S|=N$ and $\beta=\lfloor N/2\rfloor$, a sign is *strong* if it accepts both
--   $$U_\beta=K_\beta\sqcup K_{N-\beta}\qquad\text{and}\qquad B_\beta=\overline{U_\beta}.$$
--   5. $N_P[X]$ is the set $X$ together with all its neighbours in $P$.
--   6. The cutoff is $d=\lceil\sqrt n\rceil$, and the standing assumption of Sections 3–5 is that $f$ is nontrivial and increasing with $R_{1/3}(f)\le\delta n^{3/2}$.
--
--   All lemmas about graph properties in this mission are stated in this vocabulary.
--
--   **Formalization Note** Graphs are `SimpleGraph`s ordered by edge inclusion, so "increasing" is `Monotone`. The paper's $o(n^{3/2})$ is replaced by an explicit constant $\delta$.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, pp. 3–4, Section 2 (graph properties, interchangeable sets, ordinary restrictions); p. 5, Section 3 (regime, templates); p. 6, Section 4 (U_s, B_s, strong sign, closed neighborhoods)

import Mathlib
import Definitions.hex_67.hex_22.Def_RandAKR_Query
import Definitions.hex_69.hex_c8.Def_RandAKR_Restriction

/-!
# Graph properties, ordinary restrictions and templates

Source: X. Sun, C. Wang, arXiv:2612.06110v2, Sections 2, 3 and 4.
-/

namespace RandAKR

variable {V : Type}

/-- `f` is a graph property: it is invariant under relabelling the vertices. -/
def IsGraphProperty (f : SimpleGraph V → Bool) : Prop :=
  ∀ G H : SimpleGraph V, Nonempty (G ≃g H) → f G = f H

/-- A function of graphs on `V` as a Boolean function on the coordinate set of unordered pairs of
distinct vertices. -/
def graphFn (f : SimpleGraph V → Bool) : Set {e : Sym2 V // ¬ e.IsDiag} → Bool :=
  fun X => f (SimpleGraph.fromEdgeSet (Subtype.val '' X))

/-- The randomized query complexity `R_{1/3}(f)` in the adjacency-query model. -/
noncomputable def graphR (f : SimpleGraph V → Bool) : ℕ := R (graphFn f)

/-- The restriction `ρ` of `f` as a Boolean function on its free pairs. -/
def graphRestrictFn (f : SimpleGraph V → Bool) (ρ : Restriction (SimpleGraph V)) :
    Set ρ.free.edgeSet → Bool :=
  fun X => f (ρ.fixed ⊔ SimpleGraph.fromEdgeSet (Subtype.val '' X))

/-- The set `S` of vertices is interchangeable in the restriction `ρ`: every permutation of `S`
fixing all other vertices maps the free pairs to themselves and preserves the restriction. -/
def Interchangeable (f : SimpleGraph V → Bool) (ρ : Restriction (SimpleGraph V)) (S : Finset V) :
    Prop :=
  ∀ σ : Equiv.Perm V, (∀ v, v ∉ S → σ v = v) →
    ρ.free.map σ = ρ.free ∧ ∀ X ≤ ρ.free, f (ρ.fixed ⊔ X.map σ) = f (ρ.fixed ⊔ X)

/-- The complete graph on `S`; vertices outside `S` are isolated. -/
def completeOn (S : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The disjoint union of a clique on `S₁` and a clique on `S₂`. -/
def twoCliques (S₁ S₂ : Finset V) : SimpleGraph V := completeOn S₁ ⊔ completeOn S₂

/-- The complete bipartite graph between `S₁` and `S₂`. -/
def biclique (S₁ S₂ : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ S₁ ∧ v ∈ S₂) ∨ (u ∈ S₂ ∧ v ∈ S₁))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The restriction `ρ` is an ordinary restriction with free vertex set `S`, of order `|S|`: its
free pairs are all pairs inside `S`, and `S` is interchangeable. -/
structure IsOrdinary (f : SimpleGraph V → Bool) (ρ : Restriction (SimpleGraph V)) (S : Finset V) :
    Prop where
  free_eq : ρ.free = completeOn S
  interchangeable : Interchangeable f ρ S

/-- The three templates on the vertex set `S`: the clique, the disjoint union of two balanced
cliques, and the balanced complete bipartite graph. Balanced part sizes differ by at most one. -/
def IsTemplate [DecidableEq V] (S : Finset V) (Λ : SimpleGraph V) : Prop :=
  Λ = completeOn S ∨
    ∃ S₁ S₂ : Finset V, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧
      S₁.card ≤ S₂.card + 1 ∧ S₂.card ≤ S₁.card + 1 ∧
      (Λ = twoCliques S₁ S₂ ∨ Λ = biclique S₁ S₂)

/-- The sign `s` is strong in an ordinary restriction with free vertex set `S`, `|S| = N`: with
`β = ⌊N/2⌋`, it accepts both `U_β = K_β ⊔ K_{N-β}` and its complement `B_β`, for every choice of
the part of size `β`. -/
def IsStrong [DecidableEq V] (f : SimpleGraph V → Bool) (ρ : Restriction (SimpleGraph V))
    (S : Finset V) (s : Bool) : Prop :=
  ∀ A ⊆ S, A.card = S.card / 2 →
    ρ.Accepts f s (twoCliques A (S \ A)) ∧ ρ.Accepts f s (biclique A (S \ A))

/-- `N_P[X]`: the set `X` together with all its neighbours in `P`. -/
def closedNbhd (P : SimpleGraph V) (X : Set V) : Set V := {v | v ∈ X ∨ ∃ x ∈ X, P.Adj x v}

/-- The cutoff `d = ⌈√n⌉`. -/
noncomputable def cutoff (n : ℕ) : ℕ := ⌈Real.sqrt n⌉₊

/-- The standing assumption of Sections 3–5 with an explicit constant: `f` is a nontrivial
increasing property of graphs on `n` vertices with `R_{1/3}(f) ≤ δ n^{3/2}`. -/
structure IsLowCost {n : ℕ} (δ : ℝ) (f : SimpleGraph (Fin n) → Bool) : Prop where
  property : IsGraphProperty f
  monotone : Monotone f
  nontrivial : IsNontrivial f
  cost : (graphR f : ℝ) ≤ δ * (n : ℝ) ^ (3 / 2 : ℝ)

end RandAKR


