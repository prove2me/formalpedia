-- Prove2me | Definitions.hex_d0.hex_6a.Def_OptCorrEqEFG_Encoding
-- name    : OptCorrEqEFG_Encoding
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:18.834175+00:00
-- url     : https://prove2.me/theorems/d06a628d-2a29-583b-bdf0-9abef028f233
-- title:
--   Binary encoding of games and of Threshold instances
-- statement:
--   For algorithmic purposes all probabilities and payoffs are rationals in binary and the number $n$ of players is part of the input (pp. 7–8).
--
--   1. A game is written as flat data: $n$; for each player the list of action counts $|A(I)|$ of its information sets; and the list of nodes, each with its kind (leaf with its payoff list, chance node, or node of player $i$ in information set $I$) and its parent edge (parent index with a chance probability or an action, or none for the root).
--   2. **Valid data**: a payoff for every player at every leaf, player indices below $n$, parent indices smaller than the node's own index, and the described game is well-formed with perfect recall.
--   3. **Code**: $n$, the action counts and the nodes in the published self-delimiting binary codes (numbers in binary, rationals as reduced numerator and denominator, lists prefixed by their length) over a four-letter alphabet, each letter written as two bits. The code is injective (proved).
--   4. A **Threshold instance** $(G,\omega,\lambda)$: a valid game, the $n$ rational coefficients of $\omega(x)=\sum_i\omega_ix_i$ and a rational threshold $\lambda$, coded one after the other.
--   5. A game has **two players and no chance node** if $n=2$ and no node is a chance node.
--
--   **Formalization Note** This is one fixed binary encoding of size linear in the bit size of the game; every complexity statement of the mission uses it.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 2, pp. 7–8

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game
import Definitions.hex_34.hex_29.Def_FixpReciprocal_frame

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical
open OnlineCRS.Combine FixpReciprocal

/-!
# Binary encoding of games and of Threshold instances

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2, Section 2, p. 8: "For algorithmic purposes, we assume
all probabilities and payoffs are rational numbers encoded in binary", with the number `n` of
players part of the input (p. 7).

**Formalization Note.**
* A game is given as flat data `EFGData`: the number `n` of players, for each player the list of
  the action counts `|A(I)|` of its information sets, and the list of nodes, node `k` carrying its
  kind (leaf with its payoff list, chance node, or node of player `i` in information set `I`) and
  the edge from its parent (parent index with a chance probability `inl q` or an action `inr a`;
  `none` for the root). `toEFG` reads this data as an `EFG (Fin N)`.
* `Valid` requires the data to describe a well-formed game with perfect recall (the standing
  assumption of the paper, p. 8): one payoff per player at every leaf, player indices below `n`,
  every parent index smaller than the node's own index (so node `0` is the root), and
  `WellFormed ∧ PerfectRecall` for `toEFG`.
* The encoding is the binary self-delimiting code of the published `FixpReciprocal.fNat`,
  `fRat`, `fList` (numbers in binary, rationals as binary numerator and denominator, lists
  prefixed by their length) over the four-letter alphabet `OnlineCRS.Combine.Sym = Fin 4`, and
  `encBool` writes each letter as two bits. It is injective (`encData_injective`), and its length
  is linear in the bit size of the game.
* A Threshold instance `(G, ω, λ)` is a valid game, the `n` rational coefficients of the linear
  objective `ω(x) = Σ_i ω_i x_i`, and a rational threshold `λ`.
-/

/-- The kind of a node in the flat data. -/
inductive FlatKind where
  | leaf (u : List ℚ)
  | chance
  | player (i I : ℕ)

/-- Flat data of an extensive-form game: players, information sets with their action counts,
and nodes (kind and labelled parent edge). -/
structure EFGData where
  /-- the number of players -/
  n : ℕ
  /-- `acts[i][I] = |A(I)|` for each information set `I` of player `i` -/
  acts : List (List ℕ)
  /-- node `k`: its kind and the edge `(parent index, label)` into it (`none` at the root) -/
  nodes : List (FlatKind × Option (ℕ × (ℚ ⊕ ℕ)))

namespace EFGData

/-- The game described by the data, on the nodes `Fin N`. -/
def toEFG (d : EFGData) : EFG (Fin d.nodes.length) where
  n := d.n
  acts := fun i => d.acts.getD i.val []
  kind := fun v =>
    match (d.nodes.get v).1 with
    | FlatKind.leaf u => NodeKind.leaf (fun i => u.getD i.val 0)
    | FlatKind.chance => NodeKind.chance
    | FlatKind.player i I => if h : i < d.n then NodeKind.player ⟨i, h⟩ I else NodeKind.chance
  inEdge := fun v =>
    match (d.nodes.get v).2 with
    | none => none
    | some (p, l) => if h : p < d.nodes.length then some (⟨p, h⟩, l) else none

/-- The data describes a well-formed game with perfect recall. -/
def Valid (d : EFGData) : Prop :=
  d.acts.length = d.n ∧
  (∀ e ∈ d.nodes, match e.1 with
    | FlatKind.leaf u => u.length = d.n
    | FlatKind.chance => True
    | FlatKind.player i _ => i < d.n) ∧
  (∀ (v : Fin d.nodes.length) (p : ℕ) (l : ℚ ⊕ ℕ), (d.nodes.get v).2 = some (p, l) → p < v.val) ∧
  d.toEFG.WellFormed ∧ d.toEFG.PerfectRecall

/-- A two-player game without chance nodes (the setting of Theorem 4). -/
def TwoPlayerNoChance (d : EFGData) : Prop :=
  d.n = 2 ∧ ∀ e ∈ d.nodes, e.1 ≠ FlatKind.chance

/-- Code of a node kind. -/
def encKind : FlatKind → List Sym
  | FlatKind.leaf u => fNat 0 ++ fList fRat u
  | FlatKind.chance => fNat 1
  | FlatKind.player i I => fNat 2 ++ fNat i ++ fNat I

/-- Code of a parent edge. -/
def encEdge : Option (ℕ × (ℚ ⊕ ℕ)) → List Sym
  | none => fNat 0
  | some (p, Sum.inl q) => fNat 1 ++ fNat p ++ fRat q
  | some (p, Sum.inr a) => fNat 2 ++ fNat p ++ fNat a

/-- Code of a node. -/
def encNode (e : FlatKind × Option (ℕ × (ℚ ⊕ ℕ))) : List Sym := encKind e.1 ++ encEdge e.2

/-- **The binary code of a game**: `n`, the action counts, then the nodes. -/
def encData (d : EFGData) : List Sym :=
  fNat d.n ++ fList (fList fNat) d.acts ++ fList encNode d.nodes

/-- A letter of `Sym = Fin 4` written as two bits. -/
def symBits (s : Sym) : List Bool := [decide (2 ≤ s.val), decide (s.val % 2 = 1)]

/-- The code of a game as a bit string. -/
def encBool (d : EFGData) : List Bool := (encData d).flatMap symBits

theorem encKind_prefixFree : PrefixFree encKind := by
  intro a b s t h
  cases a with
  | leaf u =>
    cases b with
    | leaf u' =>
      simp only [encKind, List.append_assoc] at h
      obtain ⟨-, h⟩ := fNat_prefixFree h
      obtain ⟨h1, h2⟩ := fRat_prefixFree.fList h
      exact ⟨by rw [h1], h2⟩
    | chance =>
      simp only [encKind, List.append_assoc] at h
      exact absurd (fNat_prefixFree h).1 (by decide)
    | player i I =>
      simp only [encKind, List.append_assoc] at h
      exact absurd (fNat_prefixFree h).1 (by decide)
  | chance =>
    cases b with
    | leaf u' =>
      simp only [encKind, List.append_assoc] at h
      exact absurd (fNat_prefixFree h).1 (by decide)
    | chance =>
      simp only [encKind] at h
      exact ⟨rfl, (fNat_prefixFree h).2⟩
    | player i I =>
      simp only [encKind, List.append_assoc] at h
      exact absurd (fNat_prefixFree h).1 (by decide)
  | player i I =>
    cases b with
    | leaf u' =>
      simp only [encKind, List.append_assoc] at h
      exact absurd (fNat_prefixFree h).1 (by decide)
    | chance =>
      simp only [encKind, List.append_assoc] at h
      exact absurd (fNat_prefixFree h).1 (by decide)
    | player i' I' =>
      simp only [encKind, List.append_assoc] at h
      obtain ⟨-, h⟩ := fNat_prefixFree h
      obtain ⟨h1, h⟩ := fNat_prefixFree h
      obtain ⟨h2, h⟩ := fNat_prefixFree h
      exact ⟨by rw [h1, h2], h⟩

theorem encEdge_prefixFree : PrefixFree encEdge := by
  intro a b s t h
  rcases a with _ | ⟨p, q | x⟩ <;> rcases b with _ | ⟨p', q' | x'⟩ <;>
    simp only [encEdge, List.append_assoc] at h
  · exact ⟨rfl, (fNat_prefixFree h).2⟩
  · exact absurd (fNat_prefixFree h).1 (by decide)
  · exact absurd (fNat_prefixFree h).1 (by decide)
  · exact absurd (fNat_prefixFree h).1 (by decide)
  · obtain ⟨-, h⟩ := fNat_prefixFree h
    obtain ⟨h1, h⟩ := fNat_prefixFree h
    obtain ⟨h2, h⟩ := fRat_prefixFree h
    exact ⟨by rw [h1, h2], h⟩
  · exact absurd (fNat_prefixFree h).1 (by decide)
  · exact absurd (fNat_prefixFree h).1 (by decide)
  · exact absurd (fNat_prefixFree h).1 (by decide)
  · obtain ⟨-, h⟩ := fNat_prefixFree h
    obtain ⟨h1, h⟩ := fNat_prefixFree h
    obtain ⟨h2, h⟩ := fNat_prefixFree h
    exact ⟨by rw [h1, h2], h⟩

theorem encNode_prefixFree : PrefixFree encNode := by
  intro a b s t h
  simp only [encNode, List.append_assoc] at h
  obtain ⟨h1, h⟩ := encKind_prefixFree h
  obtain ⟨h2, h⟩ := encEdge_prefixFree h
  exact ⟨Prod.ext h1 h2, h⟩

/-- The code of a game is injective. -/
theorem encData_injective : Function.Injective encData := by
  intro a b h
  rcases a with ⟨n, acts, nodes⟩
  rcases b with ⟨n', acts', nodes'⟩
  have h' : encData ⟨n, acts, nodes⟩ ++ [] = encData ⟨n', acts', nodes'⟩ ++ [] := by
    rw [h]
  simp only [encData, List.append_assoc] at h'
  obtain ⟨h1, h'⟩ := fNat_prefixFree h'
  obtain ⟨h2, h'⟩ := (fNat_prefixFree.fList).fList h'
  obtain ⟨h3, -⟩ := encNode_prefixFree.fList h'
  subst h1 h2 h3
  rfl

end EFGData

/-- A game instance: valid flat data. -/
def GameInst : Type := {d : EFGData // d.Valid}

/-- Flat data of a Threshold instance `(G, ω, λ)`. -/
structure ThrData where
  /-- the game `G` -/
  game : EFGData
  /-- the coefficients `ω_1, …, ω_n` of the linear objective `ω(x) = Σ_i ω_i x_i` -/
  obj : List ℚ
  /-- the threshold `λ` -/
  thr : ℚ

namespace ThrData

/-- A valid Threshold instance: a valid game and one coefficient per player. -/
def Valid (x : ThrData) : Prop := x.game.Valid ∧ x.obj.length = x.game.n

/-- The objective coefficients as a function of the player. -/
def omega (x : ThrData) : Fin x.game.toEFG.n → ℚ := fun i => x.obj.getD i.val 0

/-- **The binary code of a Threshold instance** `(G, ω, λ)`. -/
def encSym (x : ThrData) : List Sym := EFGData.encData x.game ++ fList fRat x.obj ++ fRat x.thr

/-- The code of a Threshold instance as a bit string. -/
def encBool (x : ThrData) : List Bool := (encSym x).flatMap EFGData.symBits

end ThrData

/-- Threshold instances: valid flat data `(G, ω, λ)`. -/
def ThrInst : Type := {x : ThrData // x.Valid}

end OptCorrEqEFG


