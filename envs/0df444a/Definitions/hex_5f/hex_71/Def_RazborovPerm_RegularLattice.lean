-- Prove2me | Definitions.hex_5f.hex_71.Def_RazborovPerm_RegularLattice
-- name    : RazborovPerm_RegularLattice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:37.525766+00:00
-- url     : https://prove2.me/theorems/5f719720-5631-517a-831e-d6a4d39e48dc
-- title:
--   $A(f)$, regular lattices, $\delta_-$, $\delta_+$ (4) and the distance $\rho(f,\mathfrak M)$ (5)–(6)
-- statement:
--   Let $R=\iota$ be the set of variables and $B_n=\mathcal P(R)$.
--
--   1. $A(f)=\{E\in B_n\mid f(X(E))=1\}$, $X(E)$ the characteristic vector of $E$.
--   2. A family $\mathfrak M$ of monotone (up-closed) subsets of $B_n$ is a regular lattice if it contains $A(x_1),\dots,A(x_n),A(0),A(1)$ and, ordered by inclusion, is a lattice: every two members have a least upper bound $M_1\sqcup M_2$ and a greatest lower bound $M_1\sqcap M_2$ in $\mathfrak M$.
--   3. $\delta_-(M_1,M_2)=(M_1\sqcup M_2)\setminus(M_1\cup M_2)$ and $\delta_+(M_1,M_2)=(M_1\cap M_2)\setminus(M_1\sqcap M_2)$.
--   4. Elements $M,M_i,N_i$ ($1\le i\le t$) of $\mathfrak M$ are witnesses for $t$ if $M\subseteq A(f)\cup\bigcup_{i=1}^t\delta_-(M_i,N_i)$ (5) and $A(f)\subseteq M\cup\bigcup_{i=1}^t\delta_+(M_i,N_i)$ (6); the distance $\rho(f,\mathfrak M)$ is the least such $t$.
--
--   **Formalization Note** $\sqcup,\sqcap$ are the join and meet inside $\mathfrak M$, not $\cup,\cap$; `latticeJoin`/`latticeMeet` pick the (unique) join/meet when it exists and return $\emptyset$ otherwise, a value never used under `IsRegularLattice`. The theorems state existence of witnesses (`HasDistanceWitness`) rather than bounds on the `sInf` defining $\rho$.
-- source:
--   Razborov, Math. Notes 37 (1985), Sec. 1, (4)–(6), pp. 486–487

import Mathlib

set_option autoImplicit false

/-!
# Regular lattices and the distance `ρ(f, 𝔐)`

Razborov, Math. Notes 37 (1985), Sec. 1, pp. 486–487, (4)–(6).

`R = ι` (the variables), `Bₙ = 𝒫(R)` is `Finset ι`, a family of graphs/sets is a
`Set (Finset ι)`, and `A(f) = {E ∈ Bₙ | f(χ_E) = 1}`. The lattice operations `⊔`, `⊓` of a regular
lattice `𝔐` are its least upper and greatest lower bounds **inside `𝔐`** (ordered by inclusion),
not the set union and intersection.
-/

namespace RazborovPerm

variable {ι : Type*} [DecidableEq ι]

/-- `A(f) = {E ∈ Bₙ | f(X(E)) = 1}`, `X(E)` the characteristic vector of `E`. -/
def A (f : (ι → Bool) → Bool) : Set (Finset ι) :=
  {E | f (fun i => decide (i ∈ E)) = true}

/-- `J` is the join `M₁ ⊔ M₂` in the family `𝔐` ordered by inclusion. -/
def IsJoinIn (𝔐 : Set (Set (Finset ι))) (M₁ M₂ J : Set (Finset ι)) : Prop :=
  J ∈ 𝔐 ∧ M₁ ⊆ J ∧ M₂ ⊆ J ∧ ∀ N ∈ 𝔐, M₁ ⊆ N → M₂ ⊆ N → J ⊆ N

/-- `K` is the meet `M₁ ⊓ M₂` in the family `𝔐` ordered by inclusion. -/
def IsMeetIn (𝔐 : Set (Set (Finset ι))) (M₁ M₂ K : Set (Finset ι)) : Prop :=
  K ∈ 𝔐 ∧ K ⊆ M₁ ∧ K ⊆ M₂ ∧ ∀ N ∈ 𝔐, N ⊆ M₁ → N ⊆ M₂ → N ⊆ K

/-- A regular lattice (p. 486): a family of monotone (up-closed) subsets of `Bₙ` that contains
`A(x₁), …, A(xₙ), A(0), A(1)` and is a lattice under inclusion (every pair has a join and a meet
in `𝔐`). -/
structure IsRegularLattice (𝔐 : Set (Set (Finset ι))) : Prop where
  monotone_mem : ∀ M ∈ 𝔐, IsUpperSet M
  var_mem : ∀ i : ι, A (fun x => x i) ∈ 𝔐
  zero_mem : A (fun _ => false) ∈ 𝔐
  one_mem : A (fun _ => true) ∈ 𝔐
  join_exists : ∀ M₁ ∈ 𝔐, ∀ M₂ ∈ 𝔐, ∃ J, IsJoinIn 𝔐 M₁ M₂ J
  meet_exists : ∀ M₁ ∈ 𝔐, ∀ M₂ ∈ 𝔐, ∃ K, IsMeetIn 𝔐 M₁ M₂ K

open Classical in
/-- The join `M₁ ⊔ M₂` in `𝔐` (unique when it exists; `∅` is a placeholder otherwise, never used
under `IsRegularLattice`). -/
noncomputable def latticeJoin (𝔐 : Set (Set (Finset ι))) (M₁ M₂ : Set (Finset ι)) :
    Set (Finset ι) :=
  if h : ∃ J, IsJoinIn 𝔐 M₁ M₂ J then Classical.choose h else ∅

open Classical in
/-- The meet `M₁ ⊓ M₂` in `𝔐` (unique when it exists; `∅` is a placeholder otherwise, never used
under `IsRegularLattice`). -/
noncomputable def latticeMeet (𝔐 : Set (Set (Finset ι))) (M₁ M₂ : Set (Finset ι)) :
    Set (Finset ι) :=
  if h : ∃ K, IsMeetIn 𝔐 M₁ M₂ K then Classical.choose h else ∅

/-- `δ₋(M₁, M₂) = (M₁ ⊔ M₂) \ (M₁ ∪ M₂)` (4). -/
noncomputable def deltaMinus (𝔐 : Set (Set (Finset ι))) (M₁ M₂ : Set (Finset ι)) :
    Set (Finset ι) :=
  latticeJoin 𝔐 M₁ M₂ \ (M₁ ∪ M₂)

/-- `δ₊(M₁, M₂) = (M₁ ∩ M₂) \ (M₁ ⊓ M₂)` (4). -/
noncomputable def deltaPlus (𝔐 : Set (Set (Finset ι))) (M₁ M₂ : Set (Finset ι)) :
    Set (Finset ι) :=
  (M₁ ∩ M₂) \ latticeMeet 𝔐 M₁ M₂

/-- `M, Mᵢ, Nᵢ` (`1 ≤ i ≤ t`, here `i : Fin t`) are elements of `𝔐` satisfying (5) and (6):
`M ⊆ A(f) ∪ ⋃ δ₋(Mᵢ, Nᵢ)` and `A(f) ⊆ M ∪ ⋃ δ₊(Mᵢ, Nᵢ)`. -/
def IsDistanceWitness (f : (ι → Bool) → Bool) (𝔐 : Set (Set (Finset ι))) (t : ℕ)
    (M : Set (Finset ι)) (Ms Ns : Fin t → Set (Finset ι)) : Prop :=
  M ∈ 𝔐 ∧ (∀ i, Ms i ∈ 𝔐) ∧ (∀ i, Ns i ∈ 𝔐) ∧
    M ⊆ A f ∪ ⋃ i, deltaMinus 𝔐 (Ms i) (Ns i) ∧
    A f ⊆ M ∪ ⋃ i, deltaPlus 𝔐 (Ms i) (Ns i)

/-- Some `M, M₁, N₁, …, M_t, N_t ∈ 𝔐` satisfy (5)–(6). -/
def HasDistanceWitness (f : (ι → Bool) → Bool) (𝔐 : Set (Set (Finset ι))) (t : ℕ) : Prop :=
  ∃ (M : Set (Finset ι)) (Ms Ns : Fin t → Set (Finset ι)), IsDistanceWitness f 𝔐 t M Ms Ns

/-- The distance `ρ(f, 𝔐)`: the least `t` with witnesses for (5)–(6) (p. 486). The statements of
this mission use `HasDistanceWitness` directly, so they never depend on `sInf ∅ = 0`. -/
noncomputable def distance (f : (ι → Bool) → Bool) (𝔐 : Set (Set (Finset ι))) : ℕ :=
  sInf {t | HasDistanceWitness f 𝔐 t}

end RazborovPerm


