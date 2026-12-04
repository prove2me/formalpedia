-- Prove2me | Definitions.hex_0e.hex_60.Def_MinModulusPathCycleDefs
-- name    : MinModulusPathCycleDefs
-- status  : Definition
-- author  : @jarfo
-- created : 2026-10-15T17:44:11.411901+00:00
-- url     : https://prove2.me/theorems/0e600677-153d-42a4-bee5-e3202b9334c7
-- title:
--   Doubling chains, validity on finite types, and Lemma B
-- statement:
--   Three auxiliary notions used by the path/cycle branch of the cube-boundary inequality.
--
--   * `UniversalS.singTuple k E x y` is the tuple indexed by $\mathrm{Fin}\,k\sqcup\mathrm{Fin}\,E$ whose first $k$ entries form the doubling chain $x,2x,4x,\dots,2^{k-1}x$ in an additive commutative group $G$ and whose remaining $E$ entries are $y_0,\dots,y_{E-1}$.
--   * `MultiChain.ValidOn g` is validity for a tuple $g:\iota\to G$ on an arbitrary finite index type: the constant function $1$ is the only $\kappa:\iota\to\mathbb Z_{\ge0}$ with $\sum_i\kappa_i=|\iota|$ and $\sum_i\kappa_i g_i=\sum_i g_i$.
--   * `EscapingPath.LemmaB` is the proposition (Lemma B) that every finite family of pairs $(P,N)$ of disjoint subsets of $\{0,\dots,t-1\}$ satisfying three conditions blocks at most $\tfrac{384}{397}2^t$ subsets $p$, where $(P,N)$ blocks $p$ if $P\subseteq p$ and $N\cap p=\varnothing$. The conditions are: $P\ne\varnothing$; $|N|\le|P|+1$; and for distinct pairs with $|P_r|-|N_r|\le|P_{r'}|-|N_{r'}|$ the set $N_r\cap P_{r'}$ is nonempty. It is stated as the open theorem `MinModulusMission.crossing_set_pair_blocking_bound`.

import Mathlib

namespace UniversalS

section
variable {G : Type*} [AddCommGroup G]

/-- A doubling chain `2^j • x` (`j < k`) together with `E` arbitrary further elements. -/
def singTuple (k E : ℕ) (x : G) (y : Fin E → G) : Fin k ⊕ Fin E → G
  | Sum.inl j => (2 ^ j.val) • x
  | Sum.inr m => y m

end

end UniversalS

namespace MultiChain

section


/-- Validity on an arbitrary finite index type. -/
def ValidOn {ι G : Type*} [Fintype ι] [AddCommGroup G] (g : ι → G) : Prop :=
  ∀ κ : ι → ℕ, (∑ i, κ i) = Fintype.card ι → (∑ i, κ i • g i) = (∑ i, g i) → ∀ i, κ i = 1

end

end MultiChain

namespace EscapingPath

section


/-- **Lemma B**, cylinder form. A family of pairs `(P, N)` of disjoint subsets of `Fin t` with
`P ≠ ∅`, `|N| ≤ |P| + 1`, crossing by excess (`e_r ≤ e_r'` with `r ≠ r'` forces
`N_r ∩ P_r' ≠ ∅`, where `e = |P| - |N|`) blocks at most `384/397` of the rows `p ⊆ Fin t`,
where `(P, N)` blocks `p` if `P ⊆ p` and `N ∩ p = ∅`. -/
def LemmaB : Prop :=
  ∀ (t : ℕ) (F : Finset (Finset (Fin t) × Finset (Fin t))),
    (∀ r ∈ F, Disjoint r.1 r.2 ∧ r.1.Nonempty ∧ r.2.card ≤ r.1.card + 1) →
    (∀ r ∈ F, ∀ r' ∈ F, r ≠ r' →
      (r.1.card : ℤ) - r.2.card ≤ (r'.1.card : ℤ) - r'.2.card → (r.2 ∩ r'.1).Nonempty) →
    397 * ((Finset.univ : Finset (Finset (Fin t))).filter
      (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card ≤ 384 * 2 ^ t

end

end EscapingPath


