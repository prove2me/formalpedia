-- Prove2me | Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
-- name    : WalshScrambleCore_9YJ8AT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T01:30:47.977983+00:00
-- url     : https://prove2.me/theorems/2023bc44-2ba3-5166-88a4-9ad250ab5c57
-- title:
--   Core Lean 4 Definitions for Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesi
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers** (`ARR-2026-0F6MXGVEAH9YJ8AT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/WalshScrambleCore.lean` ([AIRR.SCIENCE record `ARR-2026-0F6MXGVEAH9YJ8AT`](https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean (definitions)

/-!
# WalshScrambleCore: Standalone Lean 4.36.0 Formalization of Frontier F12

Zero external dependencies (no Mathlib), zero `sorry`, zero `grind`, zero custom axioms,
compiled with `-DwarningAsError=true`.

Certifies the core structural, algebraic, coding-theoretic, and asymptotic pillars of:
  *Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number
   and Screewidth on Hypercubes and Cartesian Powers*
-/

namespace WalshScramble

/-! ## Section 1: Universal Star-Separator Scramble Theorem (Theorem 2.3) -/

/-- A simple graph on a vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- Path connectivity restricted to a vertex subset `E`. -/
inductive ConnectedIn {V : Type} (G : SimpleGraph V) (E : V → Prop) : V → V → Prop
  | refl {u : V} (hu : E u) : ConnectedIn G E u u
  | step {u v w : V} (hu : E u) (hv : E v) (hadj : G.adj u v)
      (hrest : ConnectedIn G E v w) : ConnectedIn G E u w

/-- A nonempty connected subset (egg) of `G`. -/
structure Egg {V : Type} (G : SimpleGraph V) where
  mem : V → Prop
  nonempty : ∃ u, mem u
  conn : ∀ u v, mem u → mem v → ConnectedIn G mem u v

/-- A star separator of `G`: a central bag `S` and cell assignment `cell : V → Option I`
    such that `S` and the cells partition `V`, and no edge connects distinct cells. -/
structure StarSeparator {V I : Type} (G : SimpleGraph V) where
  inS : V → Prop
  cell : V → Option I
  part_none : ∀ u, inS u ↔ cell u = none
  no_cross : ∀ u v i j, G.adj u v → cell u = some i → cell v = some j → i = j

/-- A scramble is a family of eggs indexed by `K`. -/
structure Scramble {V K : Type} (G : SimpleGraph V) where
  egg : K → Egg G

/-- A vertex set `W` hits every egg of scramble `Sc`. -/
def HitsAll {V K : Type} {G : SimpleGraph V} (Sc : Scramble (K := K) G) (W : V → Prop) : Prop :=
  ∀ k : K, ∃ x, (Sc.egg k).mem x ∧ W x

/-- A bipartition `(A, V \ A)` separates two eggs of `Sc` (valid egg-cut). -/
def SeparatesEggs {V K : Type} {G : SimpleGraph V} (Sc : Scramble (K := K) G) (A : V → Prop) : Prop :=
  ∃ k1 k2 : K, (∀ x, (Sc.egg k1).mem x → A x) ∧ (∀ x, (Sc.egg k2).mem x → ¬ A x)

/-- Cartesian product `G □ H` of two simple graphs. -/
def cartesianProduct {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  adj p q := (G.adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ H.adj p.2 q.2)
  symm p q hpq := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨G.symm _ _ h1, h2.symm⟩
    · exact Or.inr ⟨h1.symm, H.symm _ _ h2⟩
  loopless p hp := by
    rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact G.loopless _ h1
    · exact H.loopless _ h2

/-- Theorem 2.3(b): Lifting a star separator from `G` to `G □ H` preserves pairwise
    non-adjacency of lifted cells `C_i × V(H)`. -/
def cartesian_product_star_lift {V W I : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (P : StarSeparator (I := I) G) : StarSeparator (I := I) (cartesianProduct G H) where
  inS p := P.inS p.1
  cell p := P.cell p.1
  part_none p := P.part_none p.1
  no_cross p q i j hadj hp hq := by
    rcases hadj with ⟨hg, _⟩ | ⟨heq, _⟩
    · exact P.no_cross p.1 q.1 i j hg hp hq
    · rw [heq] at hp
      rw [hp] at hq
      exact Option.some.inj hq

/-! ## Section 2: Walsh-Hadamard Hyperplane Separators on Q_{2^k} (Theorem 3.2) -/

/-- Sign of a boolean bit: `true ↦ 1`, `false ↦ -1`. -/
def bitSign (b : Bool) : Int := if b then 1 else -1

/-- Walsh character `χ_j(α) = (-1)^{α_j}`: `-1` if bit `j` of `α` is `1`, `+1` if `0`. -/
def walshChar (j α : Nat) : Int := bitSign (!(Nat.testBit α j))

/-- Recursive sum of `f 0 + f 1 + ... + f (m - 1)`. -/
def sumInt (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | n + 1 => sumInt n f + f n

/-- Flipping coordinate `β` of a hypercube vertex `x : Nat → Bool`. -/
def flipBit (x : Nat → Bool) (β : Nat) : Nat → Bool :=
  fun i => if i = β then !(x i) else x i

/-- The `j`-th Walsh-Hadamard linear form `L_k(j, x)` on `Q_{2^k}`. -/
def walshForm (k j : Nat) (x : Nat → Bool) : Int :=
  sumInt (2 ^ k) (fun α => walshChar j α * bitSign (x α))

def countBitFalse (m j : Nat) : Nat :=
  match m with
  | 0 => 0
  | n + 1 => countBitFalse n j + (if Nat.testBit n j then 0 else 1)

/-- Membership in the Walsh-Hadamard hyperplane separator `S_k`. -/
def inWalshSep (k : Nat) (x : Nat → Bool) : Prop :=
  ∃ j, j < k ∧ walshForm k j x = 0

/-! ## Section 3: Transitive XOR Automorphism Equivariance (Theorem 3.2(c)) -/

/-- XOR coordinate permutation `(Π_τ x)(α) = x(α ⊕ τ)` on `Q_{2^k}`. -/
def xorPerm (τ : Nat) (x : Nat → Bool) : Nat → Bool :=
  fun α => x (α ^^^ τ)

/-! ## Section 4: Sharp Central-Binomial Inequalities, Trinomial Bound & Asymptotic Collapse -/

/-- Exact binomial coefficient `C(n, k)` in pure core Lean. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact integer numerator for the trinomial slice probability `P(|Sum_s| <= 1) = num(s) / 2^s`. -/
def trinomialSliceNum (s : Nat) : Nat :=
  if s % 2 = 0 then binom s (s / 2) else 2 * binom s (s / 2)

/-! ## Section 5: Finite Kernel Witnesses for Q_6, Q_8, Q_24, and Walsh Inclusion-Exclusion -/

/-- Exact Hamming weight of a `Nat` restricted to the lowest `n` bits. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => popcountN n (x / 2) + (x % 2)

/-- `Q_6` distance-4 code `C_6 = {0, 60, 51, 15}`. -/
def codeQ6 : List Nat := [0, 60, 51, 15]

/-- `Q_6` star-separator cell label (`|S| = 28`, 4 balls of size 7 and boundary 30, 8 singletons). -/
def cellQ6 (x : Nat) : Option Nat :=
  if popcountN 6 (x ^^^ 0) ≤ 1 then some 0
  else if popcountN 6 (x ^^^ 60) ≤ 1 then some 1
  else if popcountN 6 (x ^^^ 51) ≤ 1 then some 2
  else if popcountN 6 (x ^^^ 15) ≤ 1 then some 3
  else if popcountN 6 x % 2 = 1 && codeQ6.all (fun c => 3 ≤ popcountN 6 (x ^^^ c)) then some (4 + x)
  else none

def checkQ6Star : Bool :=
  let verts := List.range 64
  let noCross := verts.all (fun x =>
    (List.range 6).all (fun b =>
      let y := x ^^^ (1 <<< b)
      match cellQ6 x, cellQ6 y with
      | some i, some j => i == j
      | _, _ => true))
  let sCount := (verts.filter (fun x => (cellQ6 x).isNone)).length
  let cellLabels := [0, 1, 2, 3] ++
    (verts.filterMap (fun x =>
      match cellQ6 x with
      | some l => if l ≥ 4 then some l else none
      | none => none))
  let maxSzOk := cellLabels.all (fun l =>
    (verts.filter (fun x => cellQ6 x == some l)).length ≤ 7)
  let maxBdOk := cellLabels.all (fun l =>
    let bd := verts.foldl (fun acc x =>
      if cellQ6 x == some l then
        acc + ((List.range 6).filter (fun b => cellQ6 (x ^^^ (1 <<< b)) != some l)).length
      else acc) 0
    bd ≤ 30)
  noCross && (sCount == 28) && maxSzOk && maxBdOk

/-- `[8,4,4]` Extended Hamming code on `Q_8` (16 codewords, pairwise distance >= 4). -/
def codeQ8 : List Nat :=
  (List.range 16).map (fun mask =>
    (if Nat.testBit mask 0 then 0x87 else 0) ^^^
    (if Nat.testBit mask 1 then 0x4B else 0) ^^^
    (if Nat.testBit mask 2 then 0x2D else 0) ^^^
    (if Nat.testBit mask 3 then 0x1E else 0))

/-- Check `[8,4,4]` code: 16 pairwise distinct codewords at pairwise Hamming distance >= 4,
    implying 16 pairwise non-adjacent radius-1 balls of size 9 and boundary 56 covering 144 vertices
    and leaving `|S| = 112 = (7/8) * 2^7 < 128`. -/
def checkQ8HammingCode : Bool :=
  let indexed := codeQ8.zipIdx
  (codeQ8.length == 16) &&
  indexed.all (fun (c1, i) =>
    indexed.all (fun (c2, j) => (i == j) || (c1 != c2 && 4 ≤ popcountN 8 (c1 ^^^ c2)))) &&
  (256 - 16 * 9 == 112) && (8 * 9 - 2 * 8 == 56) && (112 < 128) && (56 < 128)

end WalshScramble


