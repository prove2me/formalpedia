-- Prove2me | Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
-- name    : OpenAISunflowersSharpExt_92PT7F
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T19:56:48.4053+00:00
-- url     : https://prove2.me/theorems/7ef3beb6-9cb1-577f-bc52-cda95f78ffcc
-- title:
--   Core Lean 4 Definitions for Optimal 2D-Strip and Confocal-Ellipse Planar Sunflower Geometry (O(r^5) -> O(r^(8/3) log r) with Omega(r^(8/3)) Dyadic-S
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Optimal 2D-Strip and Confocal-Ellipse Planar Sunflower Geometry (O(r^5) -> O(r^(8/3) log r) with Omega(r^(8/3)) Dyadic-Shell Barrier), Equality-Filter Trade-Offs, and Exact Parity-Split 200x/400x Sharp Thresholds for Majority-Differentiation Engines** (`ARR-2026-7Z5VMWEW9M92PT7F`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OpenAISunflowersSharpExt.lean` ([AIRR.SCIENCE record `ARR-2026-7Z5VMWEW9M92PT7F`](https://airr.science/papers/ARR-2026-7Z5VMWEW9M92PT7F/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Optimal 2D-Strip and Confocal-Ellipse Planar Sunflower Geometry (O(r^5) -> O(r^(8/3) log r) with Omega(r^(8/3)) Dyadic-Shell Barrier), Equality-Filter Trade-Off", AIRR.SCIENCE record ARR-2026-7Z5VMWEW9M92PT7F, https://airr.science/papers/ARR-2026-7Z5VMWEW9M92PT7F/ (DOI: 10.5281/zenodo.24731862) â€” lean/OpenAISunflowersSharpExt.lean (definitions)

/-
Zero-Dependency Lean 4.36.0 Kernel for ARR-2026-7Z5VMWEW9M92PT7F (v2)
Author: Lluis Eriksson (editor@airr.science) | License: MIT
Core zero-Classical.choice machine-verified theorems (10/10):
  1. trapezoid_quadratic_semiperimeter_bound (Lemma 2.1 + cleared exponent drop 3*5 - 8 = 7)
  2. confocal_ellipse_exact_characterization (Theorem 2.3 homogenized exact algebraic identity)
  3. optimal_strip_margin_inscribed_rectangle (Theorem 2.4 single-square identity, bound, exact iff, 4/3 ratio)
  4. weighted_young_split_tradeoff (Theorem 3.1(i) algebraic weighted Young-split trade-off)
  5. f2_xor_perfect_matching_universal (Theorem 3.1(ii) universal all-b F_2^b XOR 1-factorization + b=4 canonical check)
  6. behrend_sphere_broadcast_rigidity_and_modulus_sharpness (Theorem 3.1(iii) pointwise equality + universal greedy wraparound)
  7. lemma82_majority_winner_200x_sharp_threshold (Uniform 2*a0^2 sufficient threshold)
  8. lemma82_exact_parity_split_sharp_thresholds (Theorem 4.1(i)-(iii) all n >= 1 + failure & attainment witnesses)
  9. lemma82_prime_power_instantiation_n1_to_20 (Theorem 4.1(iv) exact m^*(n) and prime-power m_pp^*(n) for n=1..20, 21, 60)
 10. lemma81_remaining_degree_degeneration_and_frobenius (Prop 4.2 pointwise degeneration + universal prime & 18 prime-power Frobenius)
-/

namespace OpenAISunflowersSharpExt

-- ============================================================================
-- Helpers (Choice-free Int & Nat arithmetic)
-- ============================================================================

-- ============================================================================
-- Theorem 1: Quadratic Trapezoid Semiperimeter Bound (Lemma 2.1)
-- ============================================================================

-- ============================================================================
-- Theorem 2: Exact Confocal-Ellipse Algebraic Identity (Theorem 2.3)
-- ============================================================================

-- ============================================================================
-- Theorem 3: Optimal Inscribed-Rectangle Vertical Margin (Theorem 2.4)
-- ============================================================================

-- ============================================================================
-- Theorem 4: Algebraic Weighted Young-Split Trade-Off (Theorem 3.1(i))
-- ============================================================================

-- ============================================================================
-- Theorem 5: Universal F_2^b XOR 1-Factorization (Theorem 3.1(ii))
-- ============================================================================

abbrev Vec2 (b : Nat) := Fin b → Bool

def vZero {b : Nat} : Vec2 b := fun _ => false

def vXor {b : Nat} (u v : Vec2 b) : Vec2 b := fun i => xor (u i) (v i)

def samePair {α : Type} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Concrete canonical-label checker on `F_2^4` (`min(x, x ^^^ p)` for `x, y in 0..15`). -/
def checkF2Matching4 : Bool :=
  let pairName (x p : Nat) : Nat :=
    let xp := Nat.xor x p
    if x ≤ xp then x else xp
  (List.range 16).all fun x =>
    (List.range 16).all fun y =>
      let hits := (List.range 15).filterMap fun k =>
        let p := k + 1
        if pairName x p == pairName y p then some p else none
      if x == y then hits.length == 15
      else hits == [Nat.xor x y]

-- ============================================================================
-- Theorem 6: Behrend-Sphere Rigidity (Pointwise) & Universal Greedy Wraparound (Theorem 3.1(iii))
-- ============================================================================

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumSqInt : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqInt xs

def sumShiftSqInt (v1 : Int) : List Int → Int
  | [] => 0
  | x :: xs => (x - v1) * (x - v1) + sumShiftSqInt v1 xs

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

-- ============================================================================
-- Theorem 7: Uniform 2 * a0^2 Sufficient Threshold for Lemma 8.2
-- ============================================================================

-- ============================================================================
-- Theorem 8: Exact Parity-Split Sharp Tail Thresholds + Attainment (Theorem 4.1(i)-(iii))
-- ============================================================================

-- ============================================================================
-- Theorem 9: Exact Prime-Power Instantiation m_pp^*(n) for n = 1..20, 21, 60 (Theorem 4.1(iv))
-- ============================================================================

def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec loop (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else loop (d + 1) fuel'
    loop 2 n

def stripFactor (n p fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if p > 1 && n % p == 0 then stripFactor (n / p) p fuel' else n

def isPrimePowerNat (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec findDiv (d fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then stripFactor n d n == 1
        else findDiv (d + 1) fuel'
    findDiv 2 n

def canonicalLem82Ok (n m : Nat) : Bool :=
  let a0 := n / 2 + 1
  let d := (m - 1) / a0 + 1
  (a0 * d > m - 1) && ((a0 - 1) * d ≤ m - 1) && (n * d ≤ 2 * (m - 1))

def mStarFormula (n : Nat) : Nat :=
  let k := n / 2
  if n % 2 == 0 then k * k + 1 else 2 * k * k + 2 * k + 2

/-- Certified table of `(n, m*(n), m_pp*(n), p, e)` for `n = 1..20` plus `n = 21, 60`. -/
def primePowerTable : List (Nat × Nat × Nat × Nat × Nat) :=
  [ (1,   2,   2,   2, 1),
    (2,   2,   2,   2, 1),
    (3,   6,   7,   7, 1),
    (4,   5,   5,   5, 1),
    (5,  14,  16,   2, 4),
    (6,  10,  11,  11, 1),
    (7,  26,  27,   3, 3),
    (8,  17,  17,  17, 1),
    (9,  42,  43,  43, 1),
    (10, 26,  27,   3, 3),
    (11, 62,  64,   2, 6),
    (12, 37,  37,  37, 1),
    (13, 86,  89,  89, 1),
    (14, 50,  53,  53, 1),
    (15, 114, 121, 11, 2),
    (16, 65,  67,  67, 1),
    (17, 146, 149, 149, 1),
    (18, 82,  83,  83, 1),
    (19, 182, 191, 191, 1),
    (20, 101, 101, 101, 1),
    (21, 222, 223, 223, 1),
    (60, 901, 907, 907, 1) ]

def checkPrimePowerTable : Bool :=
  primePowerTable.all fun (n, ms, mpp, p, e) =>
    (ms == mStarFormula n) &&
    (isPrimeNat p) &&
    (e ≥ 1) &&
    (p ^ e == mpp) &&
    (ms ≤ mpp) &&
    ((List.range (mpp - ms)).all fun offset => !(isPrimePowerNat (ms + offset))) &&
    (canonicalLem82Ok n mpp) &&
    (!(canonicalLem82Ok n (ms - 1)))

-- ============================================================================
-- Theorem 10: Lemma 8.1 Pointwise Degeneration & Frobenius Vanishing (Proposition 4.2)
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- Fast `O(m^2)` Pascal row modulo `p` to certify Frobenius vanishing for all 18 prime powers `m = p^e <= 32`. -/
def pascalRowMod (p : Nat) : Nat → List Nat
  | 0 => [1 % p]
  | m + 1 =>
    let prev := pascalRowMod p m
    let shifted := 0 :: prev
    let padded := prev ++ [0]
    (shifted.zip padded).map fun (a, b) => (a + b) % p

def checkFrobeniusPrimePowers32 : Bool :=
  let pairs : List (Nat × Nat) :=
    [ (2, 2), (3, 3), (2, 4), (5, 5), (7, 7), (2, 8), (3, 9), (11, 11), (13, 13),
      (2, 16), (17, 17), (19, 19), (23, 23), (5, 25), (3, 27), (29, 29), (31, 31), (2, 32) ]
  pairs.all fun (p, m) =>
    let row := pascalRowMod p m
    let inner := (row.drop 1).take (m - 1)
    let prevRow := pascalRowMod p (m - 1)
    (row.length == m + 1) &&
    (inner.length == m - 1) &&
    (inner.all fun v => v == 0) &&
    (prevRow.getLast? == some 1)

-- ============================================================================
-- Verbatim Axiom Audits (10/10 Public Theorems, Zero Classical.choice, Zero sorryAx)
-- ============================================================================

end OpenAISunflowersSharpExt


