-- Prove2me | Definitions.hex_e9.hex_f5.Def_FrictionAuction_Polymatroid
-- name    : FrictionAuction_Polymatroid
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:24:28.373277+00:00
-- url     : https://prove2.me/theorems/e9f5eda6-bcf2-5c57-b98a-eecb78218ed0
-- title:
--   Integral polymatroids, base polyhedra, restriction and contraction
-- statement:
--   For a finite ground set $E$ and an integer vector $x\in\mathbb Z^E$ write $x(S)=\sum_{j\in S}x_j$.
--
--   1. A **polymatroid rank function** (Definition 2.3) is $\rho:2^E\to\mathbb Z$ with $\rho(\emptyset)=0$, $\rho$ monotone, and $\rho(S\cup\{e\})-\rho(S)\ge\rho(T\cup\{e\})-\rho(T)$ for $S\subseteq T$, $e\in E\setminus T$.
--   2. The **polymatroid** $P(\rho)=\{x\in\mathbb Z^E_+ : x(S)\le\rho(S)\ \forall S\subseteq E\}$ and its **base polyhedron** $B(\rho)=\{x\in P(\rho): x(E)=\rho(E)\}$ (integer points, as in Definition 2.3).
--   3. **Restriction** $\rho|_S(S')=\rho(S')$ for $S'\subseteq S$, a set function on $S$; the **contraction** of $\rho$ by $E\setminus X$ is the set function on $X$ given by $\rho^{E\setminus X}(S)=\rho(S\cup(E\setminus X))-\rho(E\setminus X)$.
--   4. $\max_S f$ and $\min_S f$ over a finite set $S$ (value $0$ on an empty set, never used), and the finite enumeration of $P(\rho)$ inside the box $\prod_j[0,\rho(\{j\})]$.
--
--   **Formalization Note** Restriction and contraction are set functions on the subtypes $S$, $X$, so $B(\rho|_S)$ and $B(\rho^{E\setminus X})$ consist of vectors indexed by $S$, $X$.
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Definition 2.3 and the basic operations, p. 6

import Mathlib

namespace FrictionAuction

/-!
# Integral polymatroids, restriction, contraction, and finite maxima

Oki and Sato, *Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework
via Discrete Convex Analysis*, arXiv:2604.10563v3, Section 2 notation (p. 4) and Definition 2.3
with the basic operations on polymatroids (p. 6).

**Formalization Note.**
* The ground set is a finite type `E`; subsets are `Finset E`; integer vectors are `E → ℤ`, and
  `x(S) = ∑_{j ∈ S} x_j` is `setSum x S`.
* `polymatroid ρ` is the paper's `P(ρ) = {x ∈ ℤ^E_+ : x(S) ≤ ρ(S) ∀ S}` (integer points, as in
  Definition 2.3); `basePoly ρ` is `B(ρ) = {x ∈ P(ρ) : x(E) = ρ(E)}`. They are defined for any
  `ρ : Finset E → ℤ`; `IsPolymatroidRank` records the three properties of Definition 2.3
  (normalized, monotone, submodular in the marginal form of the paper).
* Restriction `ρ|S` and the contraction of `ρ` by `E ∖ X` (a polymatroid on `X`,
  `ρ^{E∖X}(S) = ρ(S ∪ (E ∖ X)) − ρ(E ∖ X)`) are set functions on the subtype `↥S`, `↥X`, so that
  `B(ρ|S)` and `B(ρ^{E∖X})` are sets of vectors on `S`, `X` (no cylinder encoding).
* `finMax S f` / `finMin S f` are the maximum / minimum of `f` over a finite set `S`; on an empty
  `S` they return the junk value `0`. Every use in this mission is over a nonempty set (a demand
  set, a box containing `0`, or a polymatroid containing `0`), see `MODERATION_NOTES.md`.
* `polyFinset ρ` enumerates `P(ρ)` as a `Finset`: every `x ∈ P(ρ)` satisfies
  `0 ≤ x_j ≤ x({j}) ≤ ρ({j})`, so filtering the box `∏_j [0, ρ({j})]` by membership loses nothing.
-/

open Finset

/-- `x(S) := ∑_{j ∈ S} x_j` (p. 4). -/
def setSum {E : Type} (x : E → ℤ) (S : Finset E) : ℤ := ∑ j ∈ S, x j

/-- A polymatroid rank function (Definition 2.3, p. 6): `ρ(∅) = 0`, `ρ` monotone, and
`ρ(S ∪ {e}) − ρ(S) ≥ ρ(T ∪ {e}) − ρ(T)` for `S ⊆ T` and `e ∈ E ∖ T`. -/
def IsPolymatroidRank {E : Type} [DecidableEq E] (ρ : Finset E → ℤ) : Prop :=
  ρ ∅ = 0 ∧ (∀ S T : Finset E, S ⊆ T → ρ S ≤ ρ T) ∧
    ∀ (S T : Finset E) (e : E), S ⊆ T → e ∉ T →
      ρ (insert e T) - ρ T ≤ ρ (insert e S) - ρ S

/-- The polymatroid `P(ρ) = {x ∈ ℤ^E_+ : x(S) ≤ ρ(S) for all S ⊆ E}` (Definition 2.3, p. 6). -/
def polymatroid {E : Type} (ρ : Finset E → ℤ) : Set (E → ℤ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ S : Finset E, setSum x S ≤ ρ S}

/-- The base polyhedron `B(ρ) = {x ∈ P(ρ) : x(E) = ρ(E)}` (Definition 2.3, p. 6). -/
def basePoly {E : Type} [Fintype E] (ρ : Finset E → ℤ) : Set (E → ℤ) :=
  {x | x ∈ polymatroid ρ ∧ setSum x Finset.univ = ρ Finset.univ}

/-- Restriction `ρ|S` of a set function to `S` (p. 6), as a set function on the subtype `↥S`. -/
def restrictRank {E : Type} (ρ : Finset E → ℤ) (S : Finset E) : Finset S → ℤ :=
  fun T => ρ (T.map (Function.Embedding.subtype (· ∈ S)))

/-- The contraction of `ρ` by `E ∖ X` (p. 6), a set function on `X`:
`ρ^{E∖X}(S) = ρ(S ∪ (E ∖ X)) − ρ(E ∖ X)` for `S ⊆ X`. -/
def contractRank {E : Type} [Fintype E] [DecidableEq E] (ρ : Finset E → ℤ) (X : Finset E) :
    Finset X → ℤ :=
  fun S => ρ (S.map (Function.Embedding.subtype (· ∈ X)) ∪ (Finset.univ \ X)) -
    ρ (Finset.univ \ X)

/-- Restriction of a vector to the coordinates in `S`. -/
def restrictVec {E β : Type} (x : E → β) (S : Finset E) : S → β := fun j => x j

/-- Maximum of `f` over a finite set `S` (junk value `0` when `S = ∅`). -/
noncomputable def finMax {α β : Type} [LinearOrder β] [Zero β] (S : Finset α) (f : α → β) : β :=
  if h : S.Nonempty then S.sup' h f else 0

/-- Minimum of `f` over a finite set `S` (junk value `0` when `S = ∅`). -/
noncomputable def finMin {α β : Type} [LinearOrder β] [Zero β] (S : Finset α) (f : α → β) : β :=
  if h : S.Nonempty then S.inf' h f else 0

open Classical in
/-- `P(ρ)` as a finite set: the box `∏_j [0, ρ({j})]` filtered by membership in `P(ρ)`. -/
noncomputable def polyFinset {E : Type} [Fintype E] [DecidableEq E] (ρ : Finset E → ℤ) :
    Finset (E → ℤ) :=
  (Fintype.piFinset fun j => Finset.Icc 0 (ρ {j})).filter (fun x => x ∈ polymatroid ρ)

end FrictionAuction


