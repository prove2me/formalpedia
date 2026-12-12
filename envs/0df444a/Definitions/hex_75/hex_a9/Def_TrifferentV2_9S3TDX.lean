-- Prove2me | Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
-- name    : TrifferentV2_9S3TDX
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T18:24:07.581592+00:00
-- url     : https://prove2.me/theorems/75a91e26-86d8-59a2-8b88-5bf3170ee87a
-- title:
--   Core Lean 4 Definitions for Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Int
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lean 4** (`ARR-2026-2CVQQQDQ0N9S3TDX`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TrifferentV2.lean` ([AIRR.SCIENCE record `ARR-2026-2CVQQQDQ0N9S3TDX`](https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean (definitions)

/-
  TrifferentV2.lean — Standalone Zero-Mathlib Lean 4.36.0 Mechanization
  Paper: ARR-2026-2CVQQQDQ0N9S3TDX v2
  Title: Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting,
         F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures
         in Standalone Lean 4
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT

  Zero external imports, zero sorry, zero native_decide, zero partial,
  zero custom axioms. Checked with `-DwarningAsError=true`.
  20 numbered theorems in exact 1-to-1 correspondence with the manuscript.
-/

namespace TrifferentV2

-- ============================================================================
-- Helper arithmetic & list primitives
-- ============================================================================

def sumNat {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + sumNat t f

def sumInt {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumInt t f

def rangeFrom (start len : Nat) : List Nat :=
  (List.range len).map (fun i => start + i)

-- ============================================================================
-- PILLAR 1: UNIVERSAL TRIFFERENT CODING THEORY & EXACT BINARY-BOX IDENTITIES
-- ============================================================================

abbrev Sym := Fin 3
abbrev Word := List Sym

/-- Exact enumeration of all 3^n ternary words of length n. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    (allWords n).map ((0 : Sym) :: ·) ++
    (allWords n).map ((1 : Sym) :: ·) ++
    (allWords n).map ((2 : Sym) :: ·)

/-- Membership in a binary box represented by its omitted-symbol vector `b`:
    `x ∈ B(b)` iff `x` and `b` have the same length and disagree at every coordinate. -/
def inBox : Word → Word → Bool
  | [], [] => true
  | a :: xs, c :: bs => (a != c) && inBox xs bs
  | _, _ => false

/-- Three ternary words are trifferent (rainbow) if they have all three symbols
    {0, 1, 2} at some common coordinate. -/
def isRainbowTriple (a b c : Sym) : Bool :=
  (a != b) && (b != c) && (a != c)

def trifferentAt : Word → Word → Word → Bool
  | a :: xs, b :: ys, c :: zs =>
      isRainbowTriple a b c || trifferentAt xs ys zs
  | _, _, _ => false

/-- A formal trifferent code of length `n`: duplicate-free list of length-`n` ternary words
    such that every three pairwise distinct codewords are trifferent at some coordinate. -/
def IsTrifferentCode (n : Nat) (C : List Word) : Prop :=
  C.Nodup ∧
  (∀ x ∈ C, x.length = n) ∧
  (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → trifferentAt x y z = true)

/-- Binary-box occupancy: number of codewords of `C` falling in box `B(b)`. -/
def boxOcc (C : List Word) (b : Word) : Nat :=
  C.countP (fun x => inBox x b)

/-- Counts of empty (Z), single-occupied (S), and double-occupied (D) binary boxes in {0,1,2}^n. -/
def countZeroBoxes (n : Nat) (C : List Word) : Nat :=
  (allWords n).countP (fun b => boxOcc C b == 0)

def countSingleBoxes (n : Nat) (C : List Word) : Nat :=
  (allWords n).countP (fun b => boxOcc C b == 1)

def countDoubleBoxes (n : Nat) (C : List Word) : Nat :=
  (allWords n).countP (fun b => boxOcc C b == 2)

-- Slice extraction for recursive 3/2 upper bound
def sliceTails (a : Sym) (C : List Word) : List Word :=
  C.filterMap (fun w => match w with
    | c :: ws => if c == a then some ws else none
    | [] => none)

-- ============================================================================
-- PILLAR 2: F_9 = F_3[i]/(i^2+1), AGL(1,9) FULL BIJECTIVITY & SHARP 2-TRANSITIVITY,
--           TETRACODE GEOMETRY, AND EXACT T(1)=3, T(2)=4, T(3)=6, T(4)=9
-- ============================================================================

/-- Finite field F_9 = F_3[i] / (i^2 + 1) represented as pairs (a, b) ∈ Fin 3 × Fin 3. -/
structure F9 where
  re : Fin 3
  im : Fin 3
  deriving DecidableEq, Repr

def F9.zero : F9 := ⟨0, 0⟩
def F9.one  : F9 := ⟨1, 0⟩

def F9.add (x y : F9) : F9 := ⟨x.re + y.re, x.im + y.im⟩
def F9.neg (x : F9) : F9 := ⟨-x.re, -x.im⟩
def F9.sub (x y : F9) : F9 := F9.add x (F9.neg y)
def F9.mul (x y : F9) : F9 := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def F9.norm (x : F9) : Fin 3 := x.re * x.re + x.im * x.im

/-- Explicit multiplicative inverse in F_9 using norm N(a,b) = a^2 + b^2 ∈ {1, 2} (note 2⁻¹ = 2 in F_3). -/
def F9.inv (x : F9) : F9 :=
  let n := F9.norm x
  ⟨n * x.re, n * (-x.im)⟩

def allF9 : List F9 :=
  [⟨0,0⟩, ⟨0,1⟩, ⟨0,2⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨2,2⟩]

def allF9Units : List F9 :=
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨2,2⟩]

def aglApply (a b x : F9) : F9 := F9.add (F9.mul a x) b
def aglInvApply (a b y : F9) : F9 := F9.mul (F9.inv a) (F9.sub y b)

-- Tetracode and exact small-n optimal trifferent codes
def hammingDist : Word → Word → Nat
  | a :: xs, b :: ys => (if a == b then 0 else 1) + hammingDist xs ys
  | _, _ => 0

def tetracodeWord (a b : Sym) : Word := [a, b, a + b, a - b]

def tetracode : List Word :=
  [tetracodeWord 0 0, tetracodeWord 0 1, tetracodeWord 0 2,
   tetracodeWord 1 0, tetracodeWord 1 1, tetracodeWord 1 2,
   tetracodeWord 2 0, tetracodeWord 2 1, tetracodeWord 2 2]

def triffCode1 : List Word := [[0], [1], [2]]
def triffCode2 : List Word := [[0, 0], [0, 1], [1, 2], [2, 2]]
def triffCode3 : List Word :=
  [[0, 0, 0], [0, 1, 1], [1, 0, 2], [1, 2, 1], [2, 1, 2], [2, 2, 0]]

-- ============================================================================
-- PILLAR 3: TURÁN TRIPLE BOUNDS, DOUBLE-BOX DENSITY, LOCAL RULE |Q|,
--           AND UNIVERSAL BINOMIAL INVERSION OVER Z
-- ============================================================================

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

-- Universal Binomial Inversion over Z

def negOnePow : Nat → Int
  | 0 => 1
  | n + 1 => -negOnePow n

-- ============================================================================
-- PILLAR 4: UNIVERSAL EXACT-INTEGER ARTANH / LOGARITHM ENCLOSURES & WITNESSES
-- ============================================================================

/-- Exact integer-scaled geometric series identity:
    `(v^2 - u^2) · ∑_{j=0}^{m-1} u^{2j} v^{2(m-1-j)} = v^{2m} - u^{2m}` for `u ≤ v`. -/
def geomSumSq (u v : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => geomSumSq u v m * v ^ 2 + u ^ (2 * m)

/-- Integer-scaled artanh tail `∑_{j=0}^{m-1} (2 / (2(q+j)+1)) (u/v)^{2(q+j)+1}`
    compared term-by-term with the majorant `(2 / (2q+1)) (u/v)^{2q+1} ∑_{j=0}^{m-1} (u/v)^{2j}`.
    Cleared of denominators by `D_m = ∏_{j=0}^{m-1} (2(q+j)+1)` and `v^{2(q+m)-1}`. -/
def oddProd (q : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => oddProd q m * (2 * (q + m) + 1)

/-- Scaled numerator of `L_{q+m}(u/v) - L_q(u/v)` with exact denominator `oddProd q m * v^{2(q+m)-1}`:
    Wait: for `m = 0` it is `0`; each step multiplies previous numerator by `(2(q+m)+1) * v^2`
    and adds `2 * oddProd q m * u^{2(q+m)+1}`. -/
def artanhTailNum (u v q : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
      artanhTailNum u v q m * ((2 * (q + m) + 1) * v ^ 2) +
      2 * oddProd q m * u ^ (2 * (q + m) + 1)

-- Product code counterexample
def prodCode1x1 : List Word :=
  [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2], [2, 0], [2, 1], [2, 2]]

-- Explicit optimal 10-word length-5 trifferent code (T(5) = 10)
-- Verified trifferent by kernel; exact box profile (Z, S, D) = (55, 56, 132)
def triffCode5 : List Word :=
  [[0, 0, 0, 2, 0],
   [1, 0, 0, 0, 0],
   [1, 0, 1, 1, 1],
   [1, 1, 2, 1, 0],
   [1, 2, 0, 1, 2],
   [2, 0, 2, 2, 2],
   [2, 1, 0, 2, 1],
   [2, 1, 1, 0, 2],
   [2, 2, 1, 2, 0],
   [2, 2, 2, 0, 1]]

end TrifferentV2


