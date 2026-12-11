-- Prove2me | Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
-- name    : DualChowExtensionsSharp_915APP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T16:06:31.114307+00:00
-- url     : https://prove2.me/theorems/1da25bdc-e98f-5110-9163-0cd96a8d688e
-- title:
--   Core Lean 4 Definitions for Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 & Nullity-4 Barriers, Rank-4 Sharpness, and Unbounded Non-Diamond Rigidity** (`ARR-2026-4QBJPPCHQF915APP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/DualChowExtensionsSharp.lean` ([AIRR.SCIENCE record `ARR-2026-4QBJPPCHQF915APP`](https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean (definitions)

/-
  DualChowExtensionsSharp.lean — Zero-Dependency Lean 4.36.0 Verification Kernel
  ARR-2026-4QBJPPCHQF915APP (OV-27)
  Extends Liu-Wang-Xiao (arXiv:2611.40956v1) and Caiolo-Ferroni-Hoster (CFH26).

  Zero imports, zero sorry, zero warnings (-DwarningAsError=true),
  ZERO Classical.choice across all 16 headline theorems (4 zero-axiom theorems).
-/

namespace DualChowExtensions

/-! ### Part 1: Universal Truncation-Augmentation Coefficient Identity -/

/-! ### Part 2: Exact Paving-Plus-Coloop Cancellation & All-j S/W + Sparse W/D Monotonicity -/

/-- Prefix sum helper `sumPrefix f n = ∑_{k=0}^{n-1} f k`. -/
def sumPrefix (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPrefix f n + f n

/-! ### Part 3: Pure-Core Polynomial Engine (0 Classical.choice) for Rank-4 Infinite Linear Families -/

/-- Horner evaluation of an integer polynomial `p` (ascending powers of `x`). -/
def evalP (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * evalP x cs

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyNeg : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: polyNeg xs

def polySub (p q : List Int) : List Int := polyAdd p (polyNeg q)

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

/-- Shift polynomial `p(t + c)` by repeated composition with `[c, 1]`. -/
def polyShift (c : Int) : List Int → List Int
  | [] => []
  | a :: as => polyAdd [a] (polyMul [c, 1] (polyShift c as))

def allNonneg : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && allNonneg cs

def isPosShift (c : Int) (p : List Int) : Bool :=
  match polyShift c p with
  | [] => false
  | a :: as => decide (0 < a) && allNonneg as

/-! ### Part 4: Smoking-Gun Non-Diamond Rigidity Cert (0-Axiom) -/

/-! ### Part 5: Exact Corank-2 Nullity-1 Co-Paving Affine Interpolation -/

/-! ### Part 6: Original All-Rank Nullity-≤3 Paving Interlacing (Complete-Square Ring Identity),
              Sharp Rank-4 / Nullity-4 / Realizable Inversive-Plane S(3,24,530) Barriers,
              and Minimal n=57 / Infinite Unbounded Non-Diamond Rigidity Family -/

/-- Tail sum helper `sumRange f start len = ∑_{k=0}^{len-1} f (start + k)`. -/
def sumRange (f : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => sumRange f start len + f (start + len)

/-! ### Axiom Audit (All 16 Headline Theorems — Expect ZERO Classical.choice) -/

end DualChowExtensions


