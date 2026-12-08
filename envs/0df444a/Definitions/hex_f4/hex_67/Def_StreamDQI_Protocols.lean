-- Prove2me | Definitions.hex_f4.hex_67.Def_StreamDQI_Protocols
-- name    : StreamDQI_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:42.226869+00:00
-- url     : https://prove2.me/theorems/f4674ccc-1aff-52e5-9403-e80d0a96f876
-- title:
--   Multiparty blackboard protocols, cost, rectangles, subcube and γ-subcube-like rectangles, codimension, the hard matching structure, exposed sets, stopped paths and dangerous candidates
-- statement:
--   - **Protocols** (p. 25): a deterministic $k$-party public-blackboard protocol in binary normal form (`BProt`): at each node a party writes one bit, a function of its own input; leaves carry the output; $|\Pi|$ is the depth (worst-case number of bits). `MProt` allows arbitrary (natural-number) messages; every node is a complete-message node. The rectangle of a node is the product of the sets of each party's inputs consistent with the transcript; `pathRects` lists the rectangles along an input's path (root to leaf), `leafRect` the leaf rectangle.
--   - **Subcube rectangles** (p. 25): each factor fixes the coordinates $I_a$ and leaves the others free; **$\gamma$-dense** and **$\gamma$-subcube-like** (Definitions 6.3, 6.4): the coordinates of $I_a$ are fixed and every assignment to a set $J$ of free coordinates has probability at most $2^{-\gamma|J|}$ under the uniform distribution on the factor; the **codimension** is $\sum_a|I_a|$, with $I_a$ the fixed coordinates.
--   - **Hard distribution** (p. 25): $k=\lceil\ln n\rceil$, $\zeta=2\alpha-1-10/\ln q$; a matching structure (excluded jets $\xi_i$, a perfect matching of $\Sigma\setminus\{\xi_i\}$ per row) and orientation bits, one per edge, held by the row's owner; the list $F_i$ consists of the selected endpoints; $\mathrm{err}_F(c)=|\{i:c_i\notin F_i\}|$.
--   - **Exposed sets** (p. 26): $F_i(v)$ is $\xi_i$ together with both endpoints of every edge whose bit is fixed in the rectangle of $v$; the stopped path keeps the nodes before the first one with $\sum_i|F_i(v)|>T$; the candidates $c_1,c_2,\dots$ are the codewords of $C_H$ that become dangerous ($\ge\lceil\zeta n\rceil$ addresses in $F(v)$) after the root, in order of first appearance, ties broken by a fixed injective key, padded with $\bot$ (`none`).
--   - `protSuccess`: the probability over $S\sim\mu$ and a distribution over deterministic protocols (public and private coins) that the output is an $\alpha$-approximate maximizer; party $a$'s input is the list of each row it owns.
--
--   **Formalization Note** The candidate index is 0-based (`j = 0` is the paper's $c_1$).
-- source:
--   arXiv:2610.01902v2, Section 6, pp. 25-29; Definitions 6.3 and 6.4, p. 27

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

namespace StreamDQI

/-! Multiparty blackboard protocols, density, subcube(-like) rectangles and the objects of the
subcube-protocol analysis (arXiv:2610.01902v2, Section 6, pp. 25-29). -/

/-- A deterministic `k`-party public-blackboard protocol in binary normal form: at each internal
node party `a` writes one bit, a function of its own input `x_a ∈ X a`; the leaves carry the
output. -/
inductive BProt (k : ℕ) (X : Fin k → Type) (O : Type) where
  | leaf (o : O)
  | node (a : Fin k) (f : X a → Bool) (c0 c1 : BProt k X O)

namespace BProt

variable {k : ℕ} {X : Fin k → Type} {O : Type}

/-- The output of the protocol on input `x`. -/
def run : BProt k X O → (∀ a, X a) → O
  | .leaf o, _ => o
  | .node a f c0 c1, x => if f (x a) then c1.run x else c0.run x

/-- The worst-case communication cost `|Π|` (the depth of the protocol tree). -/
def depth : BProt k X O → ℕ
  | .leaf _ => 0
  | .node _ _ c0 c1 => max c0.depth c1.depth + 1

/-- The rectangle `X_1 × ⋯ × X_k` of the leaf reached by `x`, starting from the rectangle `R`. -/
def leafRect : BProt k X O → (∀ a, Set (X a)) → (∀ a, X a) → (∀ a, Set (X a))
  | .leaf _, R, _ => R
  | .node a f c0 c1, R, x =>
      if f (x a) then c1.leafRect (Function.update R a (R a ∩ {y | f y = f (x a)})) x
      else c0.leafRect (Function.update R a (R a ∩ {y | f y = f (x a)})) x

end BProt

/-- A deterministic `k`-party public-blackboard protocol whose messages are arbitrary
(countable) strings: at each node party `a` sends a message `f(x_a) ∈ ℕ`. Every node is a
complete-message node. -/
inductive MProt (k : ℕ) (X : Fin k → Type) (O : Type) where
  | leaf (o : O)
  | node (a : Fin k) (f : X a → ℕ) (next : ℕ → MProt k X O)

namespace MProt

variable {k : ℕ} {X : Fin k → Type} {O : Type}

/-- The output of the protocol on input `x`. -/
def run : MProt k X O → (∀ a, X a) → O
  | .leaf o, _ => o
  | .node a f next, x => (next (f (x a))).run x

/-- The rectangles of the complete-message nodes visited by input `x`, from the root (rectangle
`R`) to the leaf. -/
def pathRects : MProt k X O → (∀ a, Set (X a)) → (∀ a, X a) → List (∀ a, Set (X a))
  | .leaf _, R, _ => [R]
  | .node a f next, R, x =>
      R :: (next (f (x a))).pathRects (Function.update R a (R a ∩ {y | f y = f (x a)})) x

/-- The rectangle of the leaf reached by `x`, starting from the rectangle `R`. -/
def leafRect : MProt k X O → (∀ a, Set (X a)) → (∀ a, X a) → (∀ a, Set (X a))
  | .leaf _, R, _ => R
  | .node a f next, R, x =>
      (next (f (x a))).leafRect (Function.update R a (R a ∩ {y | f y = f (x a)})) x

end MProt

/-- The coordinates on which all points of `X ⊆ {0,1}^U` agree (the fixed coordinates). -/
noncomputable def fixedCoords {U : Type} [Fintype U] (X : Set (U → Bool)) : Finset U := by
  classical
  exact Finset.univ.filter fun c => ∀ x ∈ X, ∀ y ∈ X, x c = y c

/-- `X` is a subcube with fixed coordinate set `I`: it is the set of all points agreeing with
some `x₀` on `I` (Section 6.1, p. 25). -/
def IsSubcube {U : Type} (X : Set (U → Bool)) (I : Finset U) : Prop :=
  ∃ x₀ : U → Bool, X = {x | ∀ c ∈ I, x c = x₀ c}

/-- `X` is `γ`-subcube-like with respect to `I` (Definitions 6.3, 6.4, p. 27): the coordinates in
`I` are fixed on `X`, and the uniform distribution on the residual set (the restriction of `X` to
`U ∖ I`) is `γ`-dense: `H_∞(X_J) ≥ γ|J|` for every `J ⊆ U ∖ I`, i.e. every assignment of `J`
has probability at most `2^{−γ|J|}`. -/
def IsSubcubeLike {U : Type} (γ : ℝ) (X : Set (U → Bool)) (I : Finset U) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, ∀ c ∈ I, x c = y c) ∧
    ∀ J : Finset U, Disjoint J I → ∀ w : U → Bool,
      ((X ∩ {x | ∀ c ∈ J, x c = w c}).ncard : ℝ) ≤ (X.ncard : ℝ) * (2 : ℝ) ^ (-(γ * (J.card : ℝ)))

/-- The codimension `∑_a |I_a|` of a rectangle, with `I_a` the fixed coordinates of its `a`-th
factor (Sections 6.1, 6.2, pp. 25, 27). -/
noncomputable def codim {k : ℕ} {N : Fin k → Type} [∀ a, Fintype (N a)]
    (R : ∀ a, Set (N a → Bool)) : ℕ :=
  ∑ a, (fixedCoords (R a)).card

/-! ### The hard distribution and the subcube-protocol analysis (Section 6.1) -/

/-- The number of parties `k = ⌈h⌉`, `h = ln n`, `n = q − 1` (p. 25). -/
noncomputable def numParties (q : ℕ) : ℕ := ⌈Real.log ((q : ℝ) - 1)⌉₊

/-- `ζ = 2α − 1 − 10 / ln q` (Theorem 3.8 and p. 25). -/
noncomputable def zetaOf (α : ℝ) (q : ℕ) : ℝ := 2 * α - 1 - 10 / Real.log q

/-- The number `(|Σ| − 1)/2` of matching edges per row. -/
abbrev numEdges (q ℓ : ℕ) : ℕ := (q ^ ℓ - 1) / 2

/-- A matching structure (p. 25): for every row `i` an excluded jet `ξ_i` and a perfect matching
of `Σ ∖ {ξ_i}`, written as edges `e` with endpoints `ends i e false`, `ends i e true`; all
endpoints are distinct and differ from `ξ_i` (so they cover `Σ ∖ {ξ_i}` exactly once). -/
structure Matching (q ℓ : ℕ) where
  xi : Fin (q - 1) → Sym q ℓ
  ends : Fin (q - 1) → Fin (numEdges q ℓ) → Bool → Sym q ℓ
  ends_inj : ∀ i, Function.Injective (fun p : Fin (numEdges q ℓ) × Bool => ends i p.1 p.2)
  ends_ne : ∀ i e b, ends i e b ≠ xi i

/-- The orientation bits held by party `a`: one bit for every matching edge of every row the
party owns. -/
abbrev PartyBits (q ℓ k : ℕ) (owner : Fin (q - 1) → Fin k) (a : Fin k) : Type :=
  {p : Fin (q - 1) × Fin (numEdges q ℓ) // owner p.1 = a}

/-- A full input of orientation bits, split among the `k` parties. -/
abbrev Orient (q ℓ k : ℕ) (owner : Fin (q - 1) → Fin k) : Type :=
  ∀ a, PartyBits q ℓ k owner a → Bool

/-- The orientation bit of edge `e` of row `i`. -/
def bitOf {q ℓ k : ℕ} {owner : Fin (q - 1) → Fin k} (x : Orient q ℓ k owner) (i : Fin (q - 1))
    (e : Fin (numEdges q ℓ)) : Bool :=
  x (owner i) ⟨(i, e), rfl⟩

/-- The input list `F_i`: the endpoint of every matching edge of row `i` selected by its
orientation bit (p. 25). It has size `(|Σ| − 1)/2`. -/
noncomputable def listOf {q ℓ k : ℕ} [Fact q.Prime] {owner : Fin (q - 1) → Fin k}
    (ms : Matching q ℓ) (x : Orient q ℓ k owner) (i : Fin (q - 1)) : Finset (Sym q ℓ) := by
  classical
  exact Finset.univ.image fun e => ms.ends i e (bitOf x i e)

/-- `err_F(c) = |{i : c_i ∉ F_i}|` (p. 25). -/
noncomputable def errF {q ℓ k : ℕ} [Fact q.Prime] {owner : Fin (q - 1) → Fin k}
    (ms : Matching q ℓ) (x : Orient q ℓ k owner) (c : Fin (q - 1) → Sym q ℓ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => c i ∉ listOf ms x i).card

/-- The exposed address set `F_i(v)` of a rectangle (p. 26): `ξ_i` together with both endpoints
of every edge of row `i` whose orientation bit is fixed by the rectangle. -/
noncomputable def exposed {q ℓ k : ℕ} [Fact q.Prime] {owner : Fin (q - 1) → Fin k}
    (ms : Matching q ℓ) (R : ∀ a, Set (PartyBits q ℓ k owner a → Bool)) (i : Fin (q - 1)) :
    Finset (Sym q ℓ) := by
  classical
  exact insert (ms.xi i) ((Finset.univ.filter fun e : Fin (numEdges q ℓ) =>
      (⟨(i, e), rfl⟩ : PartyBits q ℓ k owner (owner i)) ∈ fixedCoords (R (owner i))).biUnion
    fun e => {ms.ends i e false, ms.ends i e true})

/-- `∑_i |F_i(v)|` (p. 26). -/
noncomputable def exposedTotal {q ℓ k : ℕ} [Fact q.Prime] {owner : Fin (q - 1) → Fin k}
    (ms : Matching q ℓ) (R : ∀ a, Set (PartyBits q ℓ k owner a → Bool)) : ℕ :=
  ∑ i, (exposed ms R i).card

/-- The stopped path (p. 26): the complete-message nodes visited by `x`, cut just before the first
node with `∑_i |F_i(v)| > T`. -/
noncomputable def stoppedPath {q ℓ k : ℕ} [Fact q.Prime] {owner : Fin (q - 1) → Fin k} {O : Type}
    (ms : Matching q ℓ) (T : ℝ) (Pi : MProt k (fun a => PartyBits q ℓ k owner a → Bool) O)
    (x : Orient q ℓ k owner) : List (∀ a, Set (PartyBits q ℓ k owner a → Bool)) := by
  classical
  exact (Pi.pathRects (fun _ => Set.univ) x).takeWhile
    fun R => decide (((exposedTotal ms R : ℕ) : ℝ) ≤ T)

/-- The codewords that become dangerous after the root, in order of first appearance along a
list `Q_0, Q_1, …` of dangerous sets, ties broken by the fixed injective key `ord` (p. 26): at
step `t ≥ 1` the codewords of `Q_t` not in `Q_0 ∪ ⋯ ∪ Q_{t−1}`, in increasing `ord`. -/
noncomputable def firstAppearance {q ℓ n : ℕ} [Fact q.Prime] (ord : (Fin n → Sym q ℓ) → ℕ)
    (Qs : List (Finset (Fin n → Sym q ℓ))) : List (Fin n → Sym q ℓ) := by
  classical
  exact (List.range Qs.length).flatMap fun t =>
    if t = 0 then []
    else ((Qs.getD t ∅) \ (Qs.take t).foldr (· ∪ ·) ∅).toList.mergeSort
      fun a b => decide (ord a ≤ ord b)

/-- The candidate `c_j` (`j = 0, 1, …`; `none` is the padding `⊥`) of the stopped path of `x`
(p. 26): the `j`-th codeword of `C_H` that becomes dangerous — at least `⌈ζ n⌉` of its addresses
in `F(v)` — after the root, in order of first appearance. -/
noncomputable def candidate {q ℓ k : ℕ} [Fact q.Prime] {owner : Fin (q - 1) → Fin k} {O : Type}
    (ms : Matching q ℓ) (ζ T : ℝ) (ord : (Fin (q - 1) → Sym q ℓ) → ℕ)
    (Pi : MProt k (fun a => PartyBits q ℓ k owner a → Bool) O) (x : Orient q ℓ k owner) (j : ℕ) :
    Option (Fin (q - 1) → Sym q ℓ) :=
  (firstAppearance ord ((stoppedPath ms T Pi x).map fun R =>
    Lzeta (hermiteCode (ℓ := ℓ) (Kdim q ℓ) (evalPt q)) ζ (exposed ms R)))[j]?

/-- The probability of an event over uniform orientation bits. -/
noncomputable def orientProb {q ℓ k : ℕ} (owner : Fin (q - 1) → Fin k)
    (E : Orient q ℓ k owner → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card (Orient q ℓ k owner) : ℝ)

/-! ### General protocols for Lemma 6.1 -/

/-- Party `a`'s input in Lemma 6.1: the lists `F_i` of the rows it owns. -/
abbrev ListInput (q ℓ k : ℕ) (owner : Fin (q - 1) → Fin k) (a : Fin k) : Type :=
  {i // owner i = a} → Finset (Sym q ℓ)

/-- Split an instance among the parties. -/
def splitInput {q ℓ k : ℕ} (owner : Fin (q - 1) → Fin k) (S : Fin (q - 1) → Finset (Sym q ℓ)) :
    ∀ a, ListInput q ℓ k owner a :=
  fun _ i => S i.1

/-- The success probability, over `S ∼ µ` and the protocol's randomness (a distribution over
deterministic protocols: public and private coins), that a randomized protocol outputs an
`α`-approximate maximizer. -/
noncomputable def protSuccess {q ℓ k : ℕ} [Fact q.Prime] (owner : Fin (q - 1) → Fin k) (α : ℝ)
    (Pi : PMF (BProt k (ListInput q ℓ k owner) (Fin (Kdim q ℓ) → ZMod q))) : ℝ :=
  (∑ S ∈ instances q ℓ,
      (Pi.toOuterMeasure {P | IsApproxMax α S (P.run (splitInput owner S))}).toReal) /
    ((instances q ℓ).card : ℝ)

end StreamDQI


