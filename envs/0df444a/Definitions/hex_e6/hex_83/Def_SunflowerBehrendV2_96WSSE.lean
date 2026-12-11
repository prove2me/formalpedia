-- Prove2me | Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
-- name    : SunflowerBehrendV2_96WSSE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T19:47:59.041035+00:00
-- url     : https://prove2.me/theorems/e6830234-49f8-5e4f-b23c-da88c053fbc0
-- title:
--   Core Lean 4 Definitions for Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SunflowerBehrendV2.lean` ([AIRR.SCIENCE record `ARR-2026-4D35ZWFDEB96WSSE`](https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean (definitions)

/-
  SunflowerBehrendV2.lean
  Standalone zero-dependency Lean 4.36.0 formalization
  (0 sorry, 0 native_decide, 0 custom axioms, 0 warnings)
  for ARR-2026-4D35ZWFDEB96WSSE v2:
  Arbitrary-Dimension Z^m Behrend Sphere Rigidity & Shell Pigeonhole,
  Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families,
  F_2^b XOR-Matching & Two-Head Inclusion-Exclusion Cancellation, and
  Planar Semiperimeter Surplus Certificates.
-/

namespace SunflowerBehrendV2

/-! ============================================================================
    PILLAR 1: ARBITRARY-DIMENSION Z^m BEHREND SPHERE RIGIDITY & 3-AP-FREENESS
    ============================================================================ -/

/-- Exact m-dimensional integer vector Z^m (zero Mathlib). -/
inductive IntVec : Nat → Type
  | nil : IntVec 0
  | cons {m : Nat} : Int → IntVec m → IntVec (m + 1)

namespace IntVec

def vzero : (m : Nat) → IntVec m
  | 0 => nil
  | m + 1 => cons 0 (vzero m)

def vadd : {m : Nat} → IntVec m → IntVec m → IntVec m
  | 0, nil, nil => nil
  | _ + 1, cons a x, cons b y => cons (a + b) (vadd x y)

def vsub : {m : Nat} → IntVec m → IntVec m → IntVec m
  | 0, nil, nil => nil
  | _ + 1, cons a x, cons b y => cons (a - b) (vsub x y)

def vscale (c : Int) : {m : Nat} → IntVec m → IntVec m
  | 0, nil => nil
  | _ + 1, cons a x => cons (c * a) (vscale c x)

def dot : {m : Nat} → IntVec m → IntVec m → Int
  | 0, nil, nil => 0
  | _ + 1, cons a x, cons b y => a * b + dot x y

def sqNorm {m : Nat} (x : IntVec m) : Int :=
  dot x x

def vsum (m : Nat) : List (IntVec m) → IntVec m
  | [] => vzero m
  | g :: gs => vadd g (vsum m gs)

/-- Sum of squared distances sum_{g in gs} ||g - u||^2 in Z^m. -/
def sumSqDist {m : Nat} (u : IntVec m) : List (IntVec m) → Int
  | [] => 0
  | g :: gs => sqNorm (vsub g u) + sumSqDist u gs

end IntVec

/-! ============================================================================
    PILLAR 2: REAL FINITE SET SYSTEMS, SUNFLOWERS & ABBOTT-HANSON
              SUPERMULTIPLICATIVITY M_r(k + l) >= M_r(k) * M_r(l)
    ============================================================================ -/

/-- Represent a finite subset of N by a predicate `S : Nat → Bool` with a finite
    explicit witness list (or finite canonical element list without duplicates).
    Using `NodupList` (a list of Nat with pairwise distinct elements) gives exact
    cardinality `S.length`, exact membership `x ∈ S`, and zero Mathlib! -/
def NoDup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def setEq (A B : List Nat) : Prop := ∀ x : Nat, x ∈ A ↔ x ∈ B

def setInter (A B : List Nat) : List Nat :=
  A.filter (fun x => decide (x ∈ B))

/-- A list of r sets `P` forms an r-sunflower if:
    1. P.length = r,
    2. All sets in P are pairwise distinct (under setEq),
    3. There exists a core C such that for EVERY pair of distinct positions i != j,
       setInter P[i] P[j] has exact membership C! -/
def IsSunflower (r : Nat) (P : List (List Nat)) : Prop :=
  P.length = r ∧
  (∀ i j (hi : i < P.length) (hj : j < P.length), i ≠ j → ¬ setEq (P.get ⟨i, hi⟩) (P.get ⟨j, hj⟩)) ∧
  ∃ C : Nat → Prop, ∀ i j (hi : i < P.length) (hj : j < P.length), i ≠ j →
    ∀ x : Nat, (x ∈ P.get ⟨i, hi⟩ ∧ x ∈ P.get ⟨j, hj⟩) ↔ C x

/-- A family F of k-uniform sets on ground universe U (all elements < B) is r-sunflower-free
    if no list P of r members of F forms an r-sunflower. -/
def SunflowerFree (r : Nat) (F : List (List Nat)) : Prop :=
  ∀ P : List (List Nat), (∀ S ∈ P, S ∈ F) → ¬ IsSunflower r P

def AllUniform (k : Nat) (F : List (List Nat)) : Prop :=
  ∀ S ∈ F, NoDup S ∧ S.length = k

def PairwiseDistinctSets : List (List Nat) → Prop
  | [] => True
  | A :: rest => (∀ B ∈ rest, ¬ setEq A B) ∧ PairwiseDistinctSets rest

/-- Shift every element of set B by +offset so ground sets [0..offset-1] and [offset..] are disjoint! -/
def shiftSet (offset : Nat) (B : List Nat) : List Nat :=
  B.map (fun x => x + offset)

/-- Disjoint-union Cartesian product of two set families F (on [0..U-1]) and G (shifted by +U):
    F ⊠_U G = { A ++ shiftSet U B | A ∈ F, B ∈ G }. -/
def familyProduct (U : Nat) (F G : List (List Nat)) : List (List Nat) :=
  F.flatMap (fun A => G.map (fun B => A ++ shiftSet U B))

/-- Left/right projection of a set S ∈ F ⊠_U G back into U and shifted-by-U. -/
def projLeft (U : Nat) (S : List Nat) : List Nat :=
  S.filter (fun x => decide (x < U))

def projRight (U : Nat) (S : List Nat) : List Nat :=
  (S.filter (fun x => decide (U ≤ x))).map (fun x => x - U)

/-! ============================================================================
    PILLAR 3: ARBITRARY-WIDTH F_2^b XOR-MATCHING FILTER & TWO-HEAD
              INCLUSION-EXCLUSION FALSE-TIE CANCELLATION ON REAL LISTS
    ============================================================================ -/

/-- Exact b-bit vector over F_2^b (zero Mathlib). -/
inductive BitVecF2 : Nat → Type
  | nil : BitVecF2 0
  | cons {b : Nat} : Bool → BitVecF2 b → BitVecF2 (b + 1)

namespace BitVecF2

def zero : (b : Nat) → BitVecF2 b
  | 0 => nil
  | b + 1 => cons false (zero b)

def bxor : {b : Nat} → BitVecF2 b → BitVecF2 b → BitVecF2 b
  | 0, nil, nil => nil
  | _ + 1, cons x u, cons y v => cons (xor x y) (bxor u v)

end BitVecF2

/-! ============================================================================
    PILLAR 4: BEHREND BALL SHELL PIGEONHOLE & PLANAR SEMIPERIMETER SURPLUS
    ============================================================================ -/

/-- Count elements of `xs` that map to shell radius `r` under `shell : α → Nat`. -/
def shellCount {α : Type} (shell : α → Nat) (xs : List α) (r : Nat) : Nat :=
  (xs.filter (fun x => decide (shell x = r))).length

def sumShellCounts {α : Type} (shell : α → Nat) (xs : List α) : Nat → Nat
  | 0 => shellCount shell xs 0
  | K + 1 => sumShellCounts shell xs K + shellCount shell xs (K + 1)

end SunflowerBehrendV2


