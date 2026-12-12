-- Prove2me | Definitions.hex_1e.hex_78.Def_RandAKR_CliqueChain
-- name    : RandAKR_CliqueChain
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T08:18:13.863298+00:00
-- url     : https://prove2.me/theorems/1e78394f-74e4-550e-be3a-5192ebfd6787
-- title:
--   The chain of successive clique restrictions
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   **The chain.** Start with all $n$ vertices. While fewer than $n/2$ vertices have been detached, look at the current ordinary restriction, with $N$ free vertices. Take its strong sign (the one accepting both $K_{\lfloor N/2\rfloor}\sqcup K_{\lceil N/2\rceil}$ and its complement) and the least $a\in[d,\lfloor N/2\rfloor]$ such that this sign accepts $K_a\sqcup K_{N-a}$. Detach a block of $a$ vertices: on that sign it becomes a clique with no edges to later vertices, and on the opposite sign an independent set joined to all later vertices. Call the terminal vertex set $W$.
--
--   After $i$ blocks the remaining vertices carry a restriction whose background records the prescribed adjacencies of all detached blocks. The procedure stops once at least $n/2$ vertices have been detached.
--
--   Formally, a chain is a sequence of vertex sets $D_1,\dots,D_m$ with signs such that every $D_i$ lies in the current vertex set of size $N_i$,
--   $$d\le|D_i|\le\lfloor N_i/2\rfloor ,$$
--   its sign is strong and accepts $K_{|D_i|}\sqcup K_{N_i-|D_i|}$, and no smaller admissible size is accepted on that sign.
--
--   For each sign $s$, $M_s$ is a minterm (inclusion-minimal positive input) of that sign contained in the positive completion obtained by filling $W$. A block *precedes the final run* if some later block is detached on the other sign.
--
--   This is the combinatorial object on which the proof of the $n^{3/2}$ bound for graph properties operates.
--
--   **Formalization Note** The background is recorded for the original property $f$; the background on the dual sign is its complement outside the free pairs.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 7, Section 5, paragraphs before Lemma 11

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

/-!
# The chain of successive clique restrictions

Source: X. Sun, C. Wang, arXiv:2612.06110v2, Section 5 (construction before Lemma 11).
-/

namespace RandAKR

/-- A finite sequence of vertex blocks, each with a detaching sign (`true` for the original
property, `false` for its dual). -/
structure CliqueSeq (n : ℕ) where
  /-- the number of blocks -/
  m : ℕ
  /-- the detached blocks, in order -/
  block : Fin m → Finset (Fin n)
  /-- the detaching sign of each block, relative to the original property -/
  sign : Fin m → Bool

namespace CliqueSeq

variable {n : ℕ} (C : CliqueSeq n)

/-- The vertices remaining after the first `i` blocks have been detached. -/
def rem (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ j : Fin C.m, (j : ℕ) < i → v ∉ C.block j

/-- The terminal set `W`. -/
def terminal : Finset (Fin n) := C.rem C.m

/-- The pairs fixed to `1`, for the original property, once the first `i` blocks have been detached.
A block detached on the original property is a clique with no edges to later vertices; a block
detached on the dual is an independent set joined to all later vertices. -/
def fixedGraph (i : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ j : Fin C.m, (j : ℕ) < i ∧
    ((C.sign j = true ∧ u ∈ C.block j ∧ v ∈ C.block j) ∨
      (C.sign j = false ∧
        ((u ∈ C.block j ∧ v ∈ C.rem (j + 1)) ∨ (u ∈ C.rem (j + 1) ∧ v ∈ C.block j))))
  symm := ⟨by
    rintro u v ⟨hne, j, hj, h⟩
    refine ⟨hne.symm, j, hj, ?_⟩
    rcases h with ⟨hs, hu, hv⟩ | ⟨hs, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact Or.inl ⟨hs, hv, hu⟩
    · exact Or.inr ⟨hs, Or.inr ⟨hv, hu⟩⟩
    · exact Or.inr ⟨hs, Or.inl ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The restriction after the first `i` blocks have been detached: the pairs inside the remaining
vertex set are free. -/
def restriction (i : ℕ) : Restriction (SimpleGraph (Fin n)) where
  free := completeOn (C.rem i)
  fixed := C.fixedGraph i
  disjoint := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨⟨-, hu, hv⟩, -, j, hj, h⟩
    have hu' := (Finset.mem_filter.mp hu).2 j hj
    have hv' := (Finset.mem_filter.mp hv).2 j hj
    rcases h with ⟨-, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact hu' h
    · exact hu' h
    · exact hv' h

/-- The sequence is obtained by the procedure of Section 5: while fewer than `n/2` vertices have been
detached, take the strong sign of the current restriction, which has `N` free vertices, and the
least `a ∈ [d, ⌊N/2⌋]` such that this sign accepts `U_a = K_a ⊔ K_{N-a}`, and detach a block of `a`
vertices on this sign. Stop once at least `n/2` vertices have been detached. -/
structure IsChain (f : SimpleGraph (Fin n) → Bool) : Prop where
  block_subset : ∀ i : Fin C.m, C.block i ⊆ C.rem i
  le_card : ∀ i : Fin C.m, cutoff n ≤ (C.block i).card
  card_le : ∀ i : Fin C.m, (C.block i).card ≤ (C.rem i).card / 2
  strong : ∀ i : Fin C.m, IsStrong f (C.restriction i) (C.rem i) (C.sign i)
  accepts : ∀ i : Fin C.m, (C.restriction i).Accepts f (C.sign i)
    (twoCliques (C.block i) (C.rem i \ C.block i))
  least : ∀ i : Fin C.m, ∀ A ⊆ C.rem i, cutoff n ≤ A.card → A.card < (C.block i).card →
    ¬ (C.restriction i).Accepts f (C.sign i) (twoCliques A (C.rem i \ A))
  continues : ∀ i : Fin C.m, 2 * (n - (C.rem i).card) < n
  stops : n ≤ 2 * (n - C.terminal.card)

/-- A choice of the fixed minterm `M_s` on the sign `s`: a minterm of `f` (for `s = true`) or of the
dual (for `s = false`) contained in the positive completion obtained by filling the terminal set
`W` with a clique. -/
def IsFixedMinterm (f : SimpleGraph (Fin n) → Bool) (s : Bool) (M : SimpleGraph (Fin n)) : Prop :=
  Minimal (fun G => signed f s G = true) M ∧
    M ≤ (C.restriction C.m).background s ⊔ completeOn C.terminal

/-- The block `i` precedes the final run: some later block is detached on the other sign. -/
def BeforeFinalRun (i : Fin C.m) : Prop := ∃ j : Fin C.m, i < j ∧ C.sign j ≠ C.sign i

end CliqueSeq

end RandAKR


