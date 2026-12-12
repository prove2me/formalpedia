-- Prove2me | Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15
-- name    : OV98KostkaObstructionNonAsymptoticFock_86CB15
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T13:49:46.005914+00:00
-- url     : https://prove2.me/theorems/4ea8957c-6cf6-5eda-9bd9-fc296887d830
-- title:
--   Core Lean 4 Definitions for Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and Top-Hook Dominance** (`ARR-2026-6T113DM5AT86CB15`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OV98KostkaObstructionNonAsymptoticFock.lean` ([AIRR.SCIENCE record `ARR-2026-6T113DM5AT86CB15`](https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kostka Obstructions for Relative Hermite-Biehler Positivity, Third-Order Non-Asymptotic Equicorrelated Permanent Bounds, Universal Y_3 + I_{n-3} Separation, and", AIRR.SCIENCE record ARR-2026-6T113DM5AT86CB15, https://airr.science/papers/ARR-2026-6T113DM5AT86CB15/ — lean/OV98KostkaObstructionNonAsymptoticFock.lean (definitions)

/-
  OV-98 v2 (ARR-2026-6T113DM5AT86CB15):
  Standalone zero-import Lean 4.36.0 formalization covering:
    (1) Partitions, dominance order, semistandard Young tableaux (SSYT) / Kostka
        enumeration, mod-4 phase selection, minimal excess-3 constants (-96, -72, -64),
        all-n excess >= 3 dominance theorem, and exact excess <= 2 four-family theorem;
    (2) Exact finite matrix permanents, determinants, top-hook immanants, and
        dominance defect Delta_n on Mat = Nat -> Nat -> Int:
        multiplicativity permMat(A oplus B) = permMat(A)*permMat(B),
        detMat(A oplus B) = detMat(A)*detMat(B),
        direct-sum super-additivity deltaMat(A oplus B) for all m >= 2, k >= 1,
        exact m = 1 zero-block vanishing deltaMat(0_1 oplus B) = 0,
        all-n self-reproducing Schur splitting deltaMat(addTopLeft M s),
        exact 3x3 symmetric boundary identity Delta_3 = 2(4S - 3D),
        D = 0 case Delta_3 = 8S, cubic AM-GM core, and Y_3 / Y_3 oplus I_1 zeros;
    (3) Third-order non-asymptotic rational sandwich for I_{n-2}(n) matching
        1/2 + 3/(8n) + 11/(32 n^2) on both sides (all-n numerator polynomials,
        inductive exponential tails 16 n^3 2^n < 5^n and 16384 n^6 2^n < 5^n,
        exact integer-scaled rational bases n = 4..33, and algebraic corollaries).
  Zero external imports, zero sorry, zero custom axioms, zero set_option
  (37/38 theorems purely constructive without Classical.choice;
  excess3_dominates_minimal_witness uses standard Lean 4 core
  [propext, Classical.choice, Quot.sound]).
-/

namespace OV98

/-! ### Part 1: Partitions, Dominance Order, SSYT/Kostka, and Excess Classification -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def partSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + partSum xs

def isNonInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => y ≤ x ∧ isNonInc (y :: xs)

def allPos : List Nat → Prop
  | [] => True
  | x :: xs => 0 < x ∧ allPos xs

def isPartition (p : List Nat) : Prop := isNonInc p ∧ allPos p

def excess (p : List Nat) : Nat := partSum p - p.length

def sumPred : List Nat → Nat
  | [] => 0
  | x :: xs => (x - 1) + sumPred xs

def prefixSum : List Nat → Nat → Nat
  | _, 0 => 0
  | [], _ + 1 => 0
  | x :: xs, r + 1 => x + prefixSum xs r

def dominates (lam mu : List Nat) : Prop :=
  partSum lam = partSum mu ∧ ∀ r : Nat, prefixSum mu r ≤ prefixSum lam r

def ones : Nat → List Nat
  | 0 => []
  | k + 1 => 1 :: ones k

/-- Semistandard Young Tableau (SSYT) checker and structural Kostka enumerator. -/
def isWeaklyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x ≤ y) && isWeaklyInc (y :: xs)

def rowsStrictlyInc : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => decide (x < y) && rowsStrictlyInc xs ys

def colsStrictlyInc : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rs => rowsStrictlyInc r1 r2 && colsStrictlyInc (r2 :: rs)

def countOcc (k : Nat) (T : List (List Nat)) : Nat :=
  (T.map (fun row => (row.filter (· == k)).length)).foldl (· + ·) 0

def matchesContentGo (idx : Nat) (T : List (List Nat)) : List Nat → Bool
  | [] => true
  | c :: cs => decide (countOcc idx T == c) && matchesContentGo (idx + 1) T cs

def matchesContent (mu : List Nat) (T : List (List Nat)) : Bool :=
  matchesContentGo 1 T mu && decide (T.all (fun row => row.all (fun v => 1 ≤ v && v ≤ mu.length)))

def isSSYT (lam mu : List Nat) (T : List (List Nat)) : Bool :=
  decide (T.map List.length == lam) &&
  T.all isWeaklyInc &&
  colsStrictlyInc T &&
  matchesContent mu T

def decAt : List Nat → Nat → List Nat
  | [], _ => []
  | c :: cs, 0 => (c - 1) :: cs
  | c :: cs, i + 1 => c :: decAt cs i

def mapRem (idx : Nat) : List (List Nat × List Nat) → List (List Nat × List Nat)
  | [] => []
  | (r, rem'') :: rest => (idx :: r, rem'') :: mapRem idx rest

def tryVals (cont : Nat → List Nat → List (List Nat × List Nat))
    (lb : Nat) (fullRem : List Nat) (idx : Nat) : List Nat → List (List Nat × List Nat)
  | [] => []
  | c :: cs =>
    let here :=
      if c > 0 && idx ≥ lb then
        mapRem idx (cont idx (decAt fullRem (idx - 1)))
      else []
    here ++ tryVals cont lb fullRem (idx + 1) cs

def genRows : Nat → Nat → List Nat → List Nat → List (List Nat × List Nat)
  | 0, _, _, rem => [([], rem)]
  | len' + 1, minVal, prevRow, rem =>
    let lb := match prevRow with
      | [] => minVal
      | p :: _ => max minVal (p + 1)
    let prevTail := match prevRow with
      | [] => []
      | _ :: pt => pt
    tryVals (fun idx rem' => genRows len' idx prevTail rem') lb rem 1 rem

def genSSYT : List Nat → List Nat → List Nat → List (List (List Nat))
  | [], _, rem => if rem.all (· == 0) then [[]] else []
  | rlen :: rlens, prevRow, rem =>
    (genRows rlen 1 prevRow rem).flatMap (fun (row, rem') =>
      (genSSYT rlens row rem').map (fun rest => row :: rest))

def countSSYT (lam mu : List Nat) : Nat :=
  (genSSYT lam [] mu).length

/-! ### Part 2: Finite Matrices, Permanents, Block Direct Sums, Schur Splitting, and 3x3 Delta_3 -/

abbrev Mat := Nat → Nat → Int

def sumRange : Nat → Nat → (Nat → Int) → Int
  | _, 0, _ => 0
  | lo, len + 1, f => f lo + sumRange (lo + 1) len f

def minor (M : Mat) (r c : Nat) : Mat :=
  fun i j => M (if i < r then i else i + 1) (if j < c then j else j + 1)

def blockDiag (m : Nat) (A B : Mat) : Mat :=
  fun i j =>
    if i < m ∧ j < m then A i j
    else if m ≤ i ∧ m ≤ j then B (i - m) (j - m)
    else 0

def zeroMat : Mat := fun _ _ => 0

def addTopLeft (M : Mat) (s : Int) : Mat :=
  fun i j => if i = 0 ∧ j = 0 then M 0 0 + s else M i j

def permMat : Nat → Mat → Int
  | 0, _ => 1
  | n + 1, M => sumRange 0 (n + 1) (fun j => M 0 j * permMat n (minor M 0 j))

def detMat : Nat → Mat → Int
  | 0, _ => 1
  | n + 1, M =>
    sumRange 0 (n + 1) (fun j =>
      (if j % 2 = 0 then (1 : Int) else -1) * M 0 j * detMat n (minor M 0 j))

def diagMinorSum (n : Nat) (M : Mat) : Int :=
  sumRange 0 n (fun i => M i i * permMat (n - 1) (minor M i i))

def phiTop (n : Nat) (M : Mat) : Int :=
  diagMinorSum n M - permMat n M

def deltaMat (n : Nat) (M : Mat) : Int :=
  (2 * (n : Int) - 3) * permMat n M - 2 * phiTop n M + detMat n M

/-- Exact 3x3 symmetric integer matrix constructor and exact Delta_3 theorems. -/
def sym3 (d1 d2 d3 x y z : Int) : Mat :=
  fun i j =>
    match i, j with
    | 0, 0 => d1
    | 1, 1 => d2
    | 2, 2 => d3
    | 0, 1 => x
    | 1, 0 => x
    | 0, 2 => y
    | 2, 0 => y
    | 1, 2 => z
    | 2, 1 => z
    | _, _ => 0

/-! ### Part 3: Third-Order Non-Asymptotic Rational Sandwich Matching 11/(32 n^2) -/

/-- Integer-scaled recurrence S_m(n) := n^m * I_m(n):
    S_0(n) = 1, S_{m+1}(n) = n^{m+1} - (m+1) * S_m(n). -/
def scaledI (n : Int) : Nat → Int
  | 0 => 1
  | m + 1 => n ^ (m + 1) - ((m + 1 : Nat) : Int) * scaledI n m

/-- Pure-Nat GMP-accelerated recurrence for S_m(n) = n^m * I_m(n) (valid for m <= n). -/
def scaledINat (n : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => n ^ (m + 1) - (m + 1) * scaledINat n m

/-- Exact finite-base checks for the sharpened third-order upper bound:
    32 * n^3 * S_{n-2}(n) <= (16 n^3 + 12 n^2 + 11 n + 20) * n^{n-2},
    with exact equality ONLY at n = 4, and strict < for n = 5..25. -/
def checkSharpUpper (n : Nat) : Bool :=
  let s := scaledINat n (n - 2)
  let lhs := 32 * n ^ 3 * s
  let rhs := (16 * n ^ 3 + 12 * n ^ 2 + 11 * n + 20) * n ^ (n - 2)
  if n == 4 then decide (lhs = rhs) else decide (lhs < rhs)

/-- Exact finite-base checks for the sharpened third-order lower bound:
    (16 n^3 + 12 n^2 + 11 n + 8) * n^{n-2} < 32 * n^3 * S_{n-2}(n) for n = 4..33. -/
def checkSharpLower (n : Nat) : Bool :=
  let s := scaledINat n (n - 2)
  let lhs := 32 * n ^ 3 * s
  let rhs := (16 * n ^ 3 + 12 * n ^ 2 + 11 * n + 8) * n ^ (n - 2)
  decide (rhs < lhs)

end OV98


