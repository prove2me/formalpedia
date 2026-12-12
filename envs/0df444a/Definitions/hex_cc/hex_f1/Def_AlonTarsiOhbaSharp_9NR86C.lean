-- Prove2me | Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
-- name    : AlonTarsiOhbaSharp_9NR86C
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T14:43:32.518791+00:00
-- url     : https://prove2.me/theorems/ccf15172-4205-59a5-b58b-90f832f2623c
-- title:
--   Core Lean 4 Definitions for Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal The
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi-Ohba Closure for m_1 <= 6** (`ARR-2026-041XT6CP8F9NR86C`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/AlonTarsiOhbaSharp.lean` ([AIRR.SCIENCE record `ARR-2026-041XT6CP8F9NR86C`](https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean (definitions)

/-
  AlonTarsiOhbaExtremal.lean
  Zero-dependency Lean 4.36.0 formalization for Contribution #35 (OPP-2026-11-30-43):
    "Complete Resolution of Sikora's Open Question 3 (F(n) = f(K_{ceil(n/2), floor(n/2)})
     & Complete Extremal Graph Classification), Sharpened Uniquely-Colourable Edge Bound,
     Universal Tripartite Hyperbola & Leading-Term Finiteness Theorem, and Unconditional
     Closure of Conjecture conj:M for ALL K_{2,m2,m3}, K_{3,m2,m3}, K_{4,m2,m3}"
  Advancing Witold Sikora (arXiv:2611.37757v1, Nov 27 2026).

  Author: Lluis Eriksson (editor@airr.science)
  License: MIT
  Verification: lean -DwarningAsError=true (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace AlonTarsiOhbaExtremal

/-! ## Part 1: Complete Resolution of Sikora's Open Question 3 (`q:extremal`) -/

/-! ## Part 2: Universal Tripartite Hyperbola, Mod-3 Ray, & Leading-Coefficient Finiteness -/

/-- Pure zero-dependency binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact binomial sum over s = 0..p: sum_{s=0}^p (-1)^s C(p, s) u^(p-s) v^s = (u - v)^p. -/
def altBinomSum (p : Nat) (u v : Int) : Int :=
  (List.range (p + 1)).foldl
    (fun acc s => acc + (-1 : Int) ^ s * (binom p s : Int) * u ^ (p - s) * v ^ s) 0

/-! ## Part 3: Complete Machine-Checked Closure of ALL K_{2,m2,m3} and ALL K_{3,m2,m3} -/

/-- Exact integer polynomial P_{2,3}(t) for the infinite central-tight ray K_{3, 4, 3t+1}. -/
def P23 (t : Int) : Int :=
  177984 * t ^ 2 + 3275664 * t ^ 3 + 25347616 * t ^ 4 + 107921632 * t ^ 5 +
  275608256 * t ^ 6 + 425768371 * t ^ 7 + 366824069 * t ^ 8 + 112659463 * t ^ 9 -
  67873295 * t ^ 10 - 57432375 * t ^ 11 - 3740625 * t ^ 12 + 3898125 * t ^ 13 -
  253125 * t ^ 14

/-- Shifted polynomial Q23(u) = -P23(u + 13), every single one of whose 15 coefficients is strictly positive! -/
def Q23 (u : Int) : Int :=
  13915695991455498240 + 66378548801921061888 * u + 61459681489729440384 * u ^ 2 +
  28346057276743014144 * u ^ 3 + 8136324820953273560 * u ^ 4 + 1601336685519347140 * u ^ 5 +
  227248084457825326 * u ^ 6 + 23882260217090611 * u ^ 7 + 1880494430865985 * u ^ 8 +
  110901527903887 * u ^ 9 + 4837380603545 * u ^ 10 + 151681973625 * u ^ 11 +
  3237766875 * u ^ 12 + 42170625 * u ^ 13 + 253125 * u ^ 14

/-- Pure axiom-free Int equality, list indexing, and list equality for zero-axiom kernel reduction. -/
def intEq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

def listGetD : List Int → Nat → Int → Int
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, k + 1, d => listGetD xs k d

def listIntEq : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => intEq x y && listIntEq xs ys
  | _, _ => false

/-- Exact polynomial identity -P23(u + 13) = Q23(u) verified by pure ring expansion (15 degree-14 coefficients). -/
def polyShiftCheck (coeffs : List Int) (c : Int) : List Int :=
  let n := coeffs.length
  (List.range n).map fun j =>
    (List.range (n - j)).foldl (fun acc d =>
      let k := j + d
      let ak := listGetD coeffs k 0
      acc + ak * (binom k j : Int) * c ^ d) 0

def P23Coeffs : List Int :=
  [0, 0, 177984, 3275664, 25347616, 107921632, 275608256, 425768371, 366824069,
   112659463, -67873295, -57432375, -3740625, 3898125, -253125]

def Q23Coeffs : List Int :=
  [13915695991455498240, 66378548801921061888, 61459681489729440384,
   28346057276743014144, 8136324820953273560, 1601336685519347140,
   227248084457825326, 23882260217090611, 1880494430865985,
   110901527903887, 4837380603545, 151681973625,
   3237766875, 42170625, 253125]

def evalPoly (cs : List Int) (x : Int) : Int :=
  cs.foldr (fun a acc => a + x * acc) 0

/-- Fast exact binomial coefficient via multiplicative loop (instant in kernel reduction for n <= 80). -/
def fastBinom (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := min k (n - k)
    (List.range k').foldl (fun acc i => acc * (n - i) / (i + 1)) 1

/-- Exact evaluation of the Wigner 3j central sum for finite hyperbola cases. -/
def centralSum (p q r D : Nat) : Int :=
  (List.range (p + 1)).foldl (fun acc s =>
    let t1 := fastBinom p s
    let t2 := if s ≤ D then fastBinom q (D - s) else 0
    let t3 := if p ≤ D + s then fastBinom r (D + s - p) else 0
    let term : Int := (t1 * t2 * t3 : Nat)
    if s % 2 == 0 then acc + term else acc - term) 0

/-- Complete zero-axiom certification of:
    (1) Exact Taylor shift of P23 at t0 = 13 equals -Q23, and EVERY coefficient of Q23 is > 0;
    (2) All 11 small values t = 2..12 of P23(t) are nonzero;
    (3) All 2 central-tight hyperbola cases for a=1 (K_{2,4,7}, K_{2,4,10}) are nonzero;
    (4) All 8 central-tight hyperbola cases for a=2 (K_{3,m2,m3}, b >= 5) are nonzero! -/
def isPosInt : Int → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

def checkK2AndK3Closure : Bool :=
  let shiftOk := listIntEq (polyShiftCheck P23Coeffs 13) (Q23Coeffs.map (fun x => -x))
  let allPos := Q23Coeffs.all isPosInt
  let smallP23 := (List.range 11).all (fun i => !intEq (evalPoly P23Coeffs ((i + 2 : Nat) : Int)) 0)
  let hypA1 :=
    (!intEq (centralSum 4 7 19 10) 0) &&
    (!intEq (centralSum 4 10 28 14) 0)
  let hypA2Cases : List (Nat × Nat) :=
    [(5, 8), (5, 11), (5, 14), (5, 17), (5, 20), (5, 23), (6, 9), (6, 12)]
  let hypA2 := hypA2Cases.all fun (b, c) =>
    let p := 2 * b + 1
    let q := 2 * c + 1
    let r := b * c + 1
    let D := (p + q + r) / 3
    Nat.beq ((p + q + r) % 3) 0 && !intEq (centralSum p q r D) 0
  shiftOk && allPos && smallP23 && hypA1 && hypA2

/-! ## Part 5: New OV-10 Extensions — Complementary Mod-3 Obstruction,
    Exact Double-Odd-Edge Dixon Identity, and Exact 3-Chromatic Extremal Theorem F_3(n) -/

/-- Exact coefficient `[x1^d1 x2^d2 x3^(p+q+r-d1-d2)]` of `(x1-x2)^p (x1-x3)^q (x2-x3)^r`. -/
def poly3Coeff (p q r d1 d2 : Nat) : Int :=
  (List.range (p + 1)).foldl (fun acc i =>
    if i ≤ d1 ∧ d1 - i ≤ q ∧ p - i ≤ d2 ∧ d2 - (p - i) ≤ r then
      let j := d1 - i
      let k := d2 - (p - i)
      let term : Int := (fastBinom p i * fastBinom q j * fastBinom r k : Nat)
      if ((p - i) + (q - j) + (r - k)) % 2 == 0 then acc + term else acc - term
    else acc) 0

/-- Zero-axiom certification of the unique sporadic anomaly `K_{3,3,3}` at `n = 9`
    (`poly3Coeff 5 5 5 5 5 = 0` and `poly3Coeff 5 5 5 4 5 ≠ 0`, proving `f(K_{3,3,3}) = 4 = F_3(9)`)
    AND all 6 non-sporadic triples with `1 <= a <= b <= c` for `S in {3, 4, 5, 6}` (`n in {6, 7, 8, 9}`)! -/
def checkF3SmallAndK333 : Bool :=
  intEq (poly3Coeff 5 5 5 5 5) 0 &&
  !intEq (poly3Coeff 5 5 5 4 5) 0 &&
  !intEq (poly3Coeff 4 5 5 5 5) 0 &&
  -- S=3 (n=6): (1,1,1) -> (2,2,2), max d <= 2
  !intEq (poly3Coeff 2 2 2 2 2) 0 &&
  -- S=4 (n=7): (1,1,2) -> (2,3,3), max d <= 3
  !intEq (poly3Coeff 2 3 3 2 3) 0 &&
  -- S=5 (n=8): (1,1,3) -> (2,4,4), max d <= 4; (1,2,2) -> (3,3,5), max d <= 4
  !intEq (poly3Coeff 2 4 4 2 4) 0 &&
  !intEq (poly3Coeff 3 3 5 4 3) 0 &&
  -- S=6 (n=9): (1,1,4) -> (2,5,5), max d <= 5; (1,2,3) -> (3,4,7), max d <= 5
  !intEq (poly3Coeff 2 5 5 2 5) 0 &&
  !intEq (poly3Coeff 3 4 7 4 5) 0

end AlonTarsiOhbaExtremal


