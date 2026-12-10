-- Prove2me | Definitions.hex_50.hex_15.Def_OptCompact
-- name    : OptCompact
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-09T21:57:58.565793+00:00
-- url     : https://prove2.me/theorems/50156126-998f-5a49-b048-0779a623ddf3
-- title:
--   Tight compaction, distribution, loose compaction, sorting and bipartite expanders
-- statement:
--   Definitions for the statements of OptORAMa, Section 5 and Theorem 4.1.
--
--   1. `BipGraph n d`: a $d$-regular bipartite multigraph with vertex set $[n]$ on each side, given by the right neighbours $\mathrm{nbr}(u,0),\dots,\mathrm{nbr}(u,d-1)$ of each left vertex $u$, such that every right vertex is hit by exactly $d$ of the $nd$ edges. `edges S T` $=e(S,T)$ counts edges (with multiplicity) from $S\subseteq L$ to $T\subseteq R$, and `Mixing G ε` is the expander-mixing inequality
--   $$\Bigl|e(S,T)-\frac dn|S||T|\Bigr|\le\varepsilon\,d\sqrt{|S||T|}\qquad\text{for all }S,T\subseteq[n].$$
--   2. `header hs r` is word $0$ of a record of $s\ge1$ words; marks and sorting keys are functions of the header.
--   3. `loadRecsBits x A` is `loadRecs x` followed by the bit array $A\in\{0,1\}^n$ at addresses $sn,\dots,sn+n-1$ (word $1$ for true, $0$ for false).
--   4. For arrays $x,y$ of length $n$: `IsPermOf x y` ($y=x\circ\sigma$ for a permutation $\sigma$); `IsTightCompaction mark x y` ($y$ is a permutation of $x$ and marked entries form a prefix); `IsDistribution mark x A y` ($y$ is a permutation of $x$ and $y_i$ is marked iff $A_i$); `IsSortedBy key x y` ($y$ is a permutation of $x$ with nondecreasing keys). `IsLooseCompaction mark x y` (for $y$ of any length) says the multiset of marked entries of $y$ equals that of $x$. `countMarked mark x` is the number of marked entries.
--
--   These are the input/output specifications of tight compaction, distribution, loose compaction and sorting, and the expander notion of Theorem 5.2.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Section 5 (Theorems 5.1, 5.2, 5.19, 5.21, Definition of tight/loose compaction and distribution), Theorem 4.1

import Mathlib
import Definitions.hex_fb.hex_27.Def_OblivCircuit

/-!
# Oblivious tight compaction (OptORAMa, Section 5)

Definitions for the statements of Asharov, Komargodski, Lin, Nayak, Peserico, Shi,
*OptORAMa: Optimal Oblivious RAM* (eprint 2018/892), Section 5 and Theorems 4.1, 5.2.

Records have `s ≥ 1` words; word `0` of a record is its **header**. Marks (the "real/dummy"
or "0/1" label of a ball) and sorting keys are functions of the header only, so that a circuit
whose gates touch a bounded number of cells can read them.

The circuit model (fixed gates, cost = number of cell accesses, arity bound = number of CPU
registers) is in `Definitions.Def_OblivCircuit`.
-/

namespace OptCompact

open OblivCircuit

/-! ## Bipartite expanders (Theorem 5.2) -/

/-- A `d`-regular bipartite multigraph with vertex set `Fin n` on each side: left vertex `u`
has the right neighbours `nbr u 0, …, nbr u (d-1)` (with multiplicity), and every right vertex
is hit by exactly `d` of the `n * d` edges. -/
structure BipGraph (n d : ℕ) where
  nbr : Fin n → Fin d → Fin n
  right_regular : ∀ v : Fin n,
    (Finset.univ.filter fun e : Fin n × Fin d => nbr e.1 e.2 = v).card = d

/-- `e(S, T)`: the number of edges (with multiplicity) from `S ⊆ L` to `T ⊆ R`. -/
def BipGraph.edges {n d : ℕ} (G : BipGraph n d) (S T : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin d => e.1 ∈ S ∧ G.nbr e.1 e.2 ∈ T).card

/-- The expander-mixing inequality of Theorem 5.2 with parameter `ε`:
`|e(S,T) - (d/n)|S||T|| ≤ ε d √(|S||T|)` for all `S ⊆ L`, `T ⊆ R`. -/
def BipGraph.Mixing {n d : ℕ} (G : BipGraph n d) (ε : ℝ) : Prop :=
  ∀ S T : Finset (Fin n),
    |(G.edges S T : ℝ) - (d : ℝ) * S.card * T.card / n| ≤ ε * d * Real.sqrt (S.card * T.card)

/-! ## Input/output conventions -/

/-- The header (word `0`) of a record with `s ≥ 1` words. -/
def header {w s : ℕ} (hs : 0 < s) (r : Rec w s) : Word w := r ⟨0, hs⟩

/-- Memory holding the records `x` at addresses `0, …, s*n - 1` (as in `loadRecs`) followed by
the bit array `A` at addresses `s*n, …, s*n + n - 1` (`1` for `true`, `0` for `false`). -/
def loadRecsBits {w s n : ℕ} (x : Fin n → Rec w s) (A : Fin n → Bool) : ℕ → Word w := fun a =>
  if h : s * n ≤ a ∧ a < s * n + n then
    (if A ⟨a - s * n, by omega⟩ then ⟨1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
      else Word.zero w)
  else loadRecs x a

/-- `y` is a rearrangement of `x`. -/
def IsPermOf {α : Type} {n : ℕ} (x y : Fin n → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ

/-- **Tight compaction**: `y` is a rearrangement of `x` in which every marked element comes
before every unmarked one. -/
def IsTightCompaction {α : Type} {n : ℕ} (mark : α → Bool) (x y : Fin n → α) : Prop :=
  IsPermOf x y ∧ ∀ i j : Fin n, i ≤ j → mark (y j) = true → mark (y i) = true

/-- **Loose compaction**: the (shorter) array `y` contains exactly the marked elements of `x`,
with multiplicity; its other entries are unmarked. -/
def IsLooseCompaction {α : Type} {n m : ℕ} (mark : α → Bool) (x : Fin n → α)
    (y : Fin m → α) : Prop :=
  (Finset.univ.val.map y).filter (fun a => mark a = true) =
    (Finset.univ.val.map x).filter (fun a => mark a = true)

/-- **Distribution** (Section 5.3): `y` is a rearrangement of `x` whose `i`-th element is marked
exactly when `A i = true`. -/
def IsDistribution {α : Type} {n : ℕ} (mark : α → Bool) (x : Fin n → α) (A : Fin n → Bool)
    (y : Fin n → α) : Prop :=
  IsPermOf x y ∧ ∀ i, mark (y i) = A i

/-- **Sorting** by a key: `y` is a rearrangement of `x` with nondecreasing keys. -/
def IsSortedBy {α : Type} {n : ℕ} (key : α → ℕ) (x y : Fin n → α) : Prop :=
  IsPermOf x y ∧ Monotone (key ∘ y)

/-- Number of marked entries. -/
def countMarked {α : Type} {n : ℕ} (mark : α → Bool) (x : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i => mark (x i) = true).card

end OptCompact


