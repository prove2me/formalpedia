-- Prove2me | Definitions.hex_45.hex_0b.Def_CityICM
-- name    : CityICM
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:40:45.946503+00:00
-- url     : https://prove2.me/theorems/450b4a6f-85e2-5ddf-a665-d8cbfb899e66
-- title:
--   Block-cipher-based compression functions, Merkle–Damgård and lazy sampling in the ideal-cipher model
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform counting probability over a finite type ($0$ on an empty type). `OComp Q R α` is a free monad of deterministic adaptive oracle programs with `eval` (run against a fixed answer function), `trace` (the ordered list of queries made) and `Bounded c q` (at most $q$ queries on every path, for all possible answers, repetitions counted). A cipher is `Cipher K B = K → Equiv.Perm B`; the ideal cipher is a uniform element of this finite type (eager sampling). `Query K B` has forward queries `inl (k, x)` $\mapsto E_k(x)$ and inverse queries `inr (k, y)` $\mapsto E_k^{-1}(y)$, answered by `icO E`; `point`/`points` give the (key, plaintext) pairs a run learns. Compression functions over an additive block type: `type1 φ` $=E_k(x)+\varphi_k(x)$, `noFF ψ` $=E_k(x)+\psi(k)$, Davies–Meyer `dm` $=E_m(h)+h$, Matyas–Meyer–Oseas `mmo` $=E_h(m)+m$, Miyaguchi–Preneel `mp` $=E_h(m)+m+h$. Games: `CompWin` (a collision $p\ne p'$, or a preimage of $h_0$ by the first output), `ListWin` (the same on a list of points), `advComp`, `advColl`, `advInv` (the game evaluates $f^E$ on the outputs). Plain Merkle–Damgård `mdHash` (left fold, no padding), its evaluated inputs `mdInputs`, and the explicit collision extractor `mdExtract` (backward scan). `lazyExp φ c T` is the expectation of $\varphi$ on the output of $c$ under lazy sampling of the cipher from the table $T$ of triples $(k,x,y)$.
-- source:
--   J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066; M. Stam, Blockcipher-Based Hashing Revisited, FSE 2009, https://eprint.iacr.org/2008/071; B. Preneel, R. Govaerts, J. Vandewalle, Hash Functions Based on Block Ciphers: A Synthetic Approach, CRYPTO 1993

import Mathlib

/-!
# Hash functions from block ciphers in the ideal-cipher model

* An **ideal cipher** with key space `K` and block space `B` (finite types) is a uniformly
  random family of permutations `E : K → Equiv.Perm B`, sampled eagerly as a uniform
  element of the finite type `Cipher K B`.
* Adversaries are deterministic, computationally unbounded, adaptive oracle programs
  (`OComp`) with **forward and inverse** access to `E` (`Query`, `icO`). `OComp.Bounded c q`
  says that `c` makes at most `q` queries on every path, whatever the answers; forward and
  inverse queries both count. A randomized adversary is an average of deterministic ones,
  so every bound below extends to randomized adversaries.
* Probabilities are uniform counting probabilities over `Cipher K B` (`prob`).
* Blocks form a finite abelian group `(B, +)`; for `n`-bit blocks take `B = Fin n → ZMod 2`,
  so that `|B| = 2ⁿ` and `+` is XOR.
* Contents: the Davies–Meyer, Matyas–Meyer–Oseas and Miyaguchi–Preneel compression
  functions and the general form `E_k(x) + φ_k(x)`; compression functions without
  feed-forward; the collision / inversion games; plain Merkle–Damgård iteration and its
  collision extractor; the lazy sampler for the ideal cipher.
-/

namespace CityICM

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A deterministic computation with adaptive access to an oracle with queries `Q` and
answers `R`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

namespace OComp

variable {Q R α : Type}

/-- Run against the oracle `O`. -/
def eval (O : Q → R) : OComp Q R α → α
  | .ret a => a
  | .query x k => eval O (k (O x))

/-- The queries made when run against `O`, in order (with repetitions). -/
def trace (O : Q → R) : OComp Q R α → List Q
  | .ret _ => []
  | .query x k => x :: trace O (k (O x))

/-- At most `n` oracle queries (counted with repetition) on every path, i.e. for all
possible oracle answers. -/
def Bounded : OComp Q R α → ℕ → Prop
  | .ret _, _ => True
  | .query _ k, n => 0 < n ∧ ∀ r, Bounded (k r) (n - 1)

end OComp

/-! ## The ideal cipher -/

/-- A block cipher: a permutation of the block space `B` for every key in `K`. -/
abbrev Cipher (K B : Type) : Type := K → Equiv.Perm B

/-- Queries to a block cipher: `.inl (k, x)` asks for `E_k(x)`, `.inr (k, y)` for
`E_k⁻¹(y)`. -/
abbrev Query (K B : Type) : Type := K × B ⊕ K × B

variable {K B : Type}

/-- The two-sided oracle of the cipher `E`. -/
def icO (E : Cipher K B) : Query K B → B
  | .inl p => E p.1 p.2
  | .inr p => (E p.1).symm p.2

/-- The (key, plaintext) pair that a query determines: `(k, x)` for the forward query
`(k, x)` and `(k, E_k⁻¹(y))` for the inverse query `(k, y)`. -/
def point (E : Cipher K B) : Query K B → K × B
  | .inl p => p
  | .inr p => (p.1, (E p.1).symm p.2)

/-- The (key, plaintext) pairs whose cipher value `c` learns when run against `E`. -/
def points {α : Type} (E : Cipher K B) (c : OComp (Query K B) B α) : List (K × B) :=
  (c.trace (icO E)).map (point E)

/-! ## Compression functions -/

section Compression

variable [Add B]

/-- The compression function `(k, x) ↦ E_k(x) + φ_k(x)` with feed-forward `φ`. -/
def type1 (φ : K → B → B) (E : Cipher K B) (p : K × B) : B := E p.1 p.2 + φ p.1 p.2

/-- A compression function without feed-forward of the plaintext:
`(k, x) ↦ E_k(x) + ψ(k)`. -/
def noFF (ψ : K → B) (E : Cipher K B) (p : K × B) : B := E p.1 p.2 + ψ p.1

/-- Davies–Meyer: `f(h, m) = E_m(h) + h` (chaining value `h : B`, message block `m : K`). -/
def dm (E : Cipher K B) (p : B × K) : B := E p.2 p.1 + p.1

/-- Matyas–Meyer–Oseas: `f(h, m) = E_h(m) + m` (the key space is the block space). -/
def mmo (E : Cipher B B) (p : B × B) : B := E p.1 p.2 + p.2

/-- Miyaguchi–Preneel: `f(h, m) = E_h(m) + m + h`. -/
def mp (E : Cipher B B) (p : B × B) : B := E p.1 p.2 + p.2 + p.1

end Compression

/-! ## Games -/

/-- The winning condition of the compression-function game of Black, Rogaway and
Shrimpton with initial value `h₀`: a collision `p ≠ p'`, `f p = f p'`, or a preimage
`f p = h₀` of the initial value. -/
def CompWin {X S : Type} (f : X → S) (h₀ : S) (p p' : X) : Prop :=
  (p ≠ p' ∧ f p = f p') ∨ f p = h₀

/-- The same condition on a list of evaluated points: some point of `L` is mapped to `h₀`
or two distinct points of `L` collide. -/
def ListWin {X S : Type} (f : X → S) (h₀ : S) (L : List X) : Prop :=
  ∃ p ∈ L, f p = h₀ ∨ ∃ p' ∈ L, p ≠ p' ∧ f p = f p'

section Games

variable [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B] {X : Type}

/-- `Adv^comp`: the probability, over a uniform cipher `E`, that `A^{E, E⁻¹}` outputs
`(p, p')` with `p ≠ p'` and `f^E p = f^E p'`, or with `f^E p = h₀`. The game evaluates
`f^E` on the outputs itself; `A` need not have queried them. -/
noncomputable def advComp (f : Cipher K B → X → B) (h₀ : B)
    (A : OComp (Query K B) B (X × X)) : ℝ :=
  prob fun E : Cipher K B => CompWin (f E) h₀ (A.eval (icO E)).1 (A.eval (icO E)).2

/-- Collision probability: `A^{E, E⁻¹}` outputs `p ≠ p'` with `f^E p = f^E p'`. -/
noncomputable def advColl (f : Cipher K B → X → B) (A : OComp (Query K B) B (X × X)) : ℝ :=
  prob fun E : Cipher K B =>
    (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
      f E (A.eval (icO E)).1 = f E (A.eval (icO E)).2

/-- Inversion probability for the target `σ`: `A^{E, E⁻¹}` outputs `p` with
`f^E p = σ`. -/
noncomputable def advInv (f : Cipher K B → X → B) (σ : B) (A : OComp (Query K B) B X) : ℝ :=
  prob fun E : Cipher K B => f E (A.eval (icO E)) = σ

end Games

/-! ## Merkle–Damgård -/

section MD

variable {S M : Type}

/-- Plain Merkle–Damgård iteration of `f : S × M → S` from the initial value `iv` over a
list of message blocks (no padding, no length strengthening). -/
def mdHash (f : S × M → S) (iv : S) (bs : List M) : S := bs.foldl (fun h m => f (h, m)) iv

/-- The inputs on which `mdHash f h bs` evaluates `f`, in order. -/
def mdInputs (f : S × M → S) : S → List M → List (S × M)
  | _, [] => []
  | h, m :: ms => (h, m) :: mdInputs f (f (h, m)) ms

/-- Backward scan of two reversed input lists (last compression call first): skip equal
calls; return the first pair of different calls, or, when exactly one list runs out, the
next call of the other one (twice). -/
def extractRev [DecidableEq S] [DecidableEq M] :
    List (S × M) → List (S × M) → Option ((S × M) × (S × M))
  | p :: r, p' :: r' => if p = p' then extractRev r r' else some (p, p')
  | p :: _, [] => some (p, p)
  | [], p' :: _ => some (p', p')
  | [], [] => none

/-- The collision extractor for plain Merkle–Damgård. -/
def mdExtract [DecidableEq S] [DecidableEq M] (f : S × M → S) (iv : S) (bs bs' : List M) :
    Option ((S × M) × (S × M)) :=
  extractRev (mdInputs f iv bs).reverse (mdInputs f iv bs').reverse

end MD

/-! ## Lazy sampling -/

section Lazy

variable [DecidableEq K] [Fintype B] [DecidableEq B] {α : Type}

/-- **Lazy sampling of the ideal cipher.** `lazyExp φ c T` is the expectation of `φ` on the
output of `c` when the cipher is sampled lazily, starting from the table `T` of triples
`(k, x, y)` meaning `E_k(x) = y`. A query already determined by `T` is answered from `T`.
A fresh forward query `(k, x)` gets `y` uniform among the blocks that are not yet an
output under the key `k`; a fresh inverse query `(k, y)` gets `x` uniform among the blocks
that are not yet an input under `k`; the new triple is added to the table. -/
noncomputable def lazyExp (φ : α → ℝ) : OComp (Query K B) B α → List (K × B × B) → ℝ
  | .ret a, _ => φ a
  | .query (.inl (k, x)) cont, T =>
    match T.find? (fun t => decide (t.1 = k ∧ t.2.1 = x)) with
    | some t => lazyExp φ (cont t.2.2) T
    | none =>
      (∑ y ∈ Finset.univ.filter (fun y : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y)),
        lazyExp φ (cont y) ((k, x, y) :: T)) /
      ((Finset.univ.filter (fun y : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.2 = y))).card : ℝ)
  | .query (.inr (k, y)) cont, T =>
    match T.find? (fun t => decide (t.1 = k ∧ t.2.2 = y)) with
    | some t => lazyExp φ (cont t.2.1) T
    | none =>
      (∑ x ∈ Finset.univ.filter (fun x : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x)),
        lazyExp φ (cont x) ((k, x, y) :: T)) /
      ((Finset.univ.filter (fun x : B => ∀ t ∈ T, ¬ (t.1 = k ∧ t.2.1 = x))).card : ℝ)

end Lazy

end CityICM


