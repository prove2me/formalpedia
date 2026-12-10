-- Prove2me | Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S
-- name    : GoodSlopesFiniteRingsCore_8MWA0S
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T03:08:07.354857+00:00
-- url     : https://prove2.me/theorems/ae52b557-f994-5379-a593-97c5aed58894
-- title:
--   Core Lean 4 Definitions for Good Slopes of Permutations over Finite Commutative Rings: Universal Local Rigidity, Unit-Difference Clique Breakout, an
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Good Slopes of Permutations over Finite Commutative Rings: Universal Local Rigidity, Unit-Difference Clique Breakout, and Super-Totient Product Thresholds** (`ARR-2026-4A0ZVFDF8H8MWA0S`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/GoodSlopesFiniteRingsCore.lean` ([AIRR.SCIENCE record `ARR-2026-4A0ZVFDF8H8MWA0S`](https://airr.science/papers/ARR-2026-4A0ZVFDF8H8MWA0S/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Good Slopes of Permutations over Finite Commutative Rings: Universal Local Rigidity, Unit-Difference Clique Breakout, and Super-Totient Product Thresholds", AIRR.SCIENCE record ARR-2026-4A0ZVFDF8H8MWA0S, https://airr.science/papers/ARR-2026-4A0ZVFDF8H8MWA0S/ (DOI: 10.5281/zenodo.24731522) — src/lean/GoodSlopesFiniteRingsCore.lean (definitions)

/-
GoodSlopesFiniteRingsCore.lean
Standalone, Mathlib-free, strictly constructive Lean 4.36.0 formalization for Frontier F33
(ARR-2026-4A0ZVFDF8H8MWA0S):
"Good Slopes of Permutations over Finite Commutative Rings: Universal Local Rigidity,
Unit-Difference Clique Breakout, and Super-Totient Product Thresholds"

Scope:
  1. Pure-integer combinatorial lemmas for Theorem 1.1 (Universal Local Ring Rigidity):
     - Affine-plane Radon equidistribution (q + 1) M = q n + q M => q n = M,
     - Impossibility of all-coset coverage on fields (M = 1, q >= 2),
     - Composition-series nested pigeonhole step (preserving > (1 - 1/q) density and all-coset hits),
     - Averaging invariance step (q = q * b + C with b in {0, 1} forces constancy of b),
     - Sharp coset-rigidity dichotomy implying |G_R(f)| <= (q - 1) * M = |R^*|.
  2. Flag-shift clique-partition arithmetic for Theorem 1.2 (Unit-Difference Clique Breakout):
     - Exact (q - 1) q^{e - 2} disjoint q-clique count matching |R^*| = (q - 1) q^{e - 1},
     - Strict clique breakout q > q - 1 over Bhunia's p_0 - 1 ceiling.
  3. Super-totient breakout inequalities & coprime product bound for Theorem 1.3:
     - Equal-factor cyclic-shift breakout q^k - (q - 1)^{k - 1} > (q - 1)^k for all q >= 2, k >= 2,
     - Boolean ring universal ceiling 2^k - 1 vs |R^*| = 1,
     - Universal F_q-algebra cross-projection identity & strict breakout > |R^*|,
     - Coprime-characteristic product bound.
  4. Constructive decidable finite-ring certificates (no Classical.choice, no sorry):
     - F_2[eps]/(eps^2) swap: |G| = 2, cosets (1, 1), 2-clique of unit-difference good slopes,
     - F_3[eps]/(eps^2) swap: |G| = 6, cosets (2, 2, 2), two disjoint 3-cliques,
     - F_2[eps]/(eps^3) flag shift: |G| = 4, cosets (2, 2), verified 2-clique [0, 5],
     - F_2[x,y]/(x,y)^2 non-chain flag shift: |G| = 4, cosets (2, 2), two disjoint 2-cliques,
     - F_4 x F_2 cross-projection: |G| = 5 > |R^*| = 3,
     - F_3 x F_3 swap: |G| = 7 > |R^*| = 4.
-/

namespace GoodSlopesFiniteRingsCore

-- ============================================================================
-- Section 1: Pure-Integer Combinatorial Core of Theorem 1.1
-- ============================================================================

/-- Helper: Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Helper: Maximum of a list of natural numbers. -/
def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxList xs)

-- ============================================================================
-- Section 2: Flag-Shift Clique-Breakout Arithmetic (Theorem 1.2)
-- ============================================================================

-- ============================================================================
-- Section 3: Super-Totient Product Breakout & Coprime Rigidity (Theorem 1.3)
-- ============================================================================

/-- Theorem 1.3(a) helper: Pairwise inequality on two lists of natural numbers. -/
inductive PairwiseLe : List Nat → List Nat → Prop
  | nil : PairwiseLe [] []
  | cons {a b : Nat} {xs ys : List Nat} : a ≤ b → PairwiseLe xs ys → PairwiseLe (a :: xs) (b :: ys)

/-- Product of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

-- ============================================================================
-- Section 4: Constructive Decidable Finite-Ring Certificates
-- ============================================================================

/-- Check whether a function g : Nat -> Nat on {0, ..., n - 1} is a bijection. -/
def isBijection (n : Nat) (g : Nat → Nat) : Bool :=
  (List.range n).all fun y => (List.range n).any fun x => g x == y

/-- List all good slopes of f : Nat -> Nat over a finite ring given by add/mul tables. -/
def goodSlopeList (n : Nat) (add mul : Nat → Nat → Nat) (f : Nat → Nat) : List Nat :=
  (List.range n).filter fun m => isBijection n (fun x => add (f x) (mul m x))

/-- Check that a list of natural numbers has no duplicate elements. -/
def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodup xs

/-- Verify that `clique` is a duplicate-free subset of `gs` of size `k` whose pairwise distinct
differences all satisfy `isUnitDiff a b = true`. -/
def verifyUnitClique (gs clique : List Nat) (isUnitDiff : Nat → Nat → Bool) (k : Nat) : Bool :=
  listNodup clique &&
  clique.length == k &&
  clique.all (fun m => gs.contains m) &&
  clique.all (fun a => clique.all (fun b => a == b || isUnitDiff a b))

-- Certificate 1: F_2[eps]/(eps^2), elements encoded as 2*a + b (a, b in {0, 1})
def f2DualAdd (x y : Nat) : Nat :=
  let a1 := x / 2; let b1 := x % 2
  let a2 := y / 2; let b2 := y % 2
  2 * ((a1 + a2) % 2) + ((b1 + b2) % 2)

def f2DualMul (x y : Nat) : Nat :=
  let a1 := x / 2; let b1 := x % 2
  let a2 := y / 2; let b2 := y % 2
  2 * ((a1 * a2) % 2) + ((a1 * b2 + b1 * a2) % 2)

def f2DualSwap (x : Nat) : Nat :=
  2 * (x % 2) + (x / 2)

def f2DualUnitDiff (x y : Nat) : Bool :=
  (x / 2) != (y / 2)

-- Certificate 2: F_3[eps]/(eps^2), elements encoded as 3*a + b (a, b in {0, 1, 2})
def f3DualAdd (x y : Nat) : Nat :=
  let a1 := x / 3; let b1 := x % 3
  let a2 := y / 3; let b2 := y % 3
  3 * ((a1 + a2) % 3) + ((b1 + b2) % 3)

def f3DualMul (x y : Nat) : Nat :=
  let a1 := x / 3; let b1 := x % 3
  let a2 := y / 3; let b2 := y % 3
  3 * ((a1 * a2) % 3) + ((a1 * b2 + b1 * a2) % 3)

def f3DualSwap (x : Nat) : Nat :=
  3 * (x % 3) + (x / 3)

def f3DualUnitDiff (x y : Nat) : Bool :=
  (x / 3) != (y / 3)

-- Certificate 3: F_2[eps]/(eps^3), elements encoded as 4*a0 + 2*a1 + a2
def f2Eps3Add (x y : Nat) : Nat :=
  let a0 := x / 4; let a1 := (x / 2) % 2; let a2 := x % 2
  let b0 := y / 4; let b1 := (y / 2) % 2; let b2 := y % 2
  4 * ((a0 + b0) % 2) + 2 * ((a1 + b1) % 2) + ((a2 + b2) % 2)

def f2Eps3Mul (x y : Nat) : Nat :=
  let a0 := x / 4; let a1 := (x / 2) % 2; let a2 := x % 2
  let b0 := y / 4; let b1 := (y / 2) % 2; let b2 := y % 2
  4 * ((a0 * b0) % 2) + 2 * ((a0 * b1 + a1 * b0) % 2) + ((a0 * b2 + a1 * b1 + a2 * b0) % 2)

def f2Eps3Shift (x : Nat) : Nat :=
  let a0 := x / 4; let a1 := (x / 2) % 2; let a2 := x % 2
  4 * a1 + 2 * a2 + a0

def f2Bit3UnitDiff (x y : Nat) : Bool :=
  (x / 4) != (y / 4)

-- Certificate 4: Non-chain local ring F_2[x,y]/(x,y)^2, elements encoded as 4*a0 + 2*a1 + a2
def f2XYMul (x y : Nat) : Nat :=
  let a0 := x / 4; let a1 := (x / 2) % 2; let a2 := x % 2
  let b0 := y / 4; let b1 := (y / 2) % 2; let b2 := y % 2
  4 * ((a0 * b0) % 2) + 2 * ((a0 * b1 + a1 * b0) % 2) + ((a0 * b2 + a2 * b0) % 2)

-- Certificate 5: F_4 x F_2 cross-projection achieving |G| = 5 > |R^*| = 3
-- Elements encoded as 4*x0 + 2*x1 + y (x = x0 + x1*t in F_4, t^2 = 1 + t; y in F_2)
def f4xF2Mul (u v : Nat) : Nat :=
  let x0 := u / 4; let x1 := (u / 2) % 2; let y := u % 2
  let a0 := v / 4; let a1 := (v / 2) % 2; let b := v % 2
  let c0 := (x0 * a0 + x1 * a1) % 2
  let c1 := (x0 * a1 + x1 * a0 + x1 * a1) % 2
  4 * c0 + 2 * c1 + ((y * b) % 2)

def f4xF2CrossProj (u : Nat) : Nat :=
  let x0 := u / 4; let x1 := (u / 2) % 2; let y := u % 2
  4 * y + 2 * x1 + x0

-- Certificate 6: F_3 x F_3 swap achieving |G| = 7 > |R^*| = 4
def f3xF3Mul (u v : Nat) : Nat :=
  3 * (((u / 3) * (v / 3)) % 3) + (((u % 3) * (v % 3)) % 3)

end GoodSlopesFiniteRingsCore


