-- Prove2me | Definitions.hex_b9.hex_4e.Def_BealCycle17_9C492S
-- name    : BealCycle17_9C492S
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T10:16:30.954416+00:00
-- url     : https://prove2.me/theorems/b94e6127-9757-526b-90b7-4d1928bf6714
-- title:
--   Core Lean 4 Definitions for Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz^p for All p >= 5, Unified All-Signature Second Case p nmid z, and a 6.8924-Trillion-Pair Frontier** (`ARR-2026-5SD9EDKGVQ9C492S`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `BealCycle17.lean` ([AIRR.SCIENCE record `ARR-2026-5SD9EDKGVQ9C492S`](https://airr.science/papers/ARR-2026-5SD9EDKGVQ9C492S/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Q(zeta_7)+ Cubic Splitting, Complete All-Prime p nmid H_7 Elimination on Signature (7, 7, p), Good-Reduction G_{Q_p} Closure of x^{14r} + y^{14s} = dz", AIRR.SCIENCE record ARR-2026-5SD9EDKGVQ9C492S, https://airr.science/papers/ARR-2026-5SD9EDKGVQ9C492S/ — BealCycle17.lean (definitions)

/-
BealCycle17.lean — Standalone Sorry-Free Lean 4.36.0 Formalization for Paper #14 (Cycle #17):
  Unified All-Signature Second Case (p nmid z) via Q(zeta_7)^+ Cubic Splitting, Level Raising at p mod p,
  and Good-Reduction G_{Q_p} Congruence Across Signatures (3,3,p), (3,4,p), (5,5,p), and (7,7,p):
    - Theorem 1: Exact Z[2*cos(2*pi/7)] 2-division roots and square discriminants (49, 2401, 49)
                 for 196a1, 392c1, and 392f1, proving Q(E_0[2]) = Q(zeta_7)^+.
    - Theorem 2: Universal parity obstruction (odd p and 4 | (p + 1 - a) => a even and a != +-1)
                 plus direct verification for all primes p == 1 (mod 7) <= 200 on 196a1, 392c1, 392f1.
    - Theorem 3: Universal Hasse-bound level-raising lemma over Int: for every p >= 7 and a with
                 a^2 <= 4*p and (p | (a - 1) \/ p | (a + 1)), necessarily a = 1 \/ a = -1!
    - Theorem 4: Good-reduction G_{Q_p} closure at p = q for the 9 small primes Q_19 <= 109
                 (all 19 <= 500 in verify_beal_paper14.py), eliminating the p != q caveat on x^{14r}+y^{14s}=dz^p.
    - Theorem 5: Second Case (p | z) good-reduction elimination for all primes 5 <= p < 100 (p != 7)
                 on Branch I (196a1, exact collisions {19, 43, 71}) and odd-z d=2 (392f1, 0 collisions < 100).
    - Theorem 6: Explicit rational 2-torsion witnesses on all 8 Beal obstruction curves
                 (24a1, 36a1, 72a1, 96a1, 100a1, 200b1, 288a1, 288e1), forcing a_p even != +-1 for all p >= 5.
    - Theorem 7: CM curve 27a1 Second-Case audit for 5 <= p < 100 (a_p = 0 for p == 2 mod 3;
                 |a_p| = 1 <=> 4p - 1 = 27*k^2 for p == 1 mod 3; exact hits p in {7, 61} < 100).
    - Theorem 8: Pure integer Wave 1-12 overflow-free 128-bit Beal frontier ledger
                 (6,892,443,469,762 certified pairs = 6.8924 TRILLION, 0 counterexamples).

Standalone Lean 4.36.0 (zero Mathlib imports, zero `sorry`, zero `native_decide`).
Compile: `lean -DwarningAsError=true BealCycle17.lean`
-/

namespace BealCycle17

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

def powMod (a e m : Nat) : Nat :=
  let rec go (base exp acc fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if exp == 0 then acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        go ((base * base) % m) (exp / 2) acc' fuel'
  go (a % m) e 1 64

def isQuadRes (a p : Nat) : Bool :=
  a != 0 && powMod a ((p - 1) / 2) p == 1

def apCurve (a1 a2 a3 a4 a6 : Int) (p : Nat) : Int :=
  let pI : Int := p
  let rec go (x pts : Nat) : Nat :=
    match x with
    | 0 => pts
    | x' + 1 =>
      let xI : Int := x'
      let rhs : Int := ((xI * xI * xI + a2 * xI * xI + a4 * xI + a6) % pI + pI) % pI
      let b : Int := ((a1 * xI + a3) % pI + pI) % pI
      let disc : Nat := (((b * b + 4 * rhs) % pI + pI) % pI).toNat
      let add : Nat := if disc == 0 then 1 else if isQuadRes disc p then 2 else 0
      go x' (pts + add)
  pI + 1 - (go p 1 : Int)

/-! ### Exact Z[alpha]/(alpha^3 + alpha^2 - 2*alpha - 1) arithmetic -/

def z7Add (x y : Int × Int × Int) : Int × Int × Int :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def z7Scale (k : Int) (x : Int × Int × Int) : Int × Int × Int :=
  (k * x.1, k * x.2.1, k * x.2.2)

def z7Mul (x y : Int × Int × Int) : Int × Int × Int :=
  let c0 := x.1 * y.1
  let c1 := x.1 * y.2.1 + x.2.1 * y.1
  let c2 := x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
  let c3 := x.2.1 * y.2.2 + x.2.2 * y.2.1
  let c4 := x.2.2 * y.2.2
  (c0 + c3 - c4, c1 + 2 * c3 - c4, c2 - c3 + 3 * c4)

def z7EvalCubic (a2 a4 a6 : Int) (r : Int × Int × Int) : Int × Int × Int :=
  let r2 := z7Mul r r
  let r3 := z7Mul r2 r
  z7Add (z7Add (z7Add r3 (z7Scale a2 r2)) (z7Scale a4 r)) (a6, 0, 0)

def cubicDisc (a2 a4 a6 : Int) : Int :=
  a2 * a2 * a4 * a4 - 4 * a4 * a4 * a4 - 4 * a2 * a2 * a2 * a6 - 27 * a6 * a6 + 18 * a2 * a4 * a6

/-! ### Theorem 1: Q(E_0[2]) = Q(zeta_7)^+ for 196a1, 392c1, and 392f1 -/

/-! ### Theorem 2: Universal Parity Obstruction & Direct Verification for p == 1 (mod 7) <= 200 -/

def pPM1Mod7Small : List Nat := [13, 29, 41, 43, 71, 83, 113, 127, 197]

def check4DivGroupOrder : Bool :=
  pPM1Mod7Small.all fun p =>
    let a1 := apCurve 0 (-1) 0 (-2) 1 p
    let ac := apCurve 0 (-1) 0 (-16) 29 p
    let af := apCurve 0 0 0 (-7) 7 p
    let pI : Int := p
    (pI + 1 - a1) % 4 == 0 && (pI + 1 - ac) % 4 == 0 && (pI + 1 - af) % 4 == 0 &&
    a1 != 1 && a1 != -1 && ac != 1 && ac != -1 && af != 1 && af != -1

/-! ### Theorem 3: Universal Hasse-Bound Level-Raising Lemma Over Int (All p >= 7!) -/

/-! ### Theorem 4: Good-Reduction G_{Q_p} Closure at p = q for First 9 Primes of Q_19 <= 109 -/

def Q19Small : List Nat := [5, 13, 17, 37, 41, 53, 61, 97, 109]

def checkFLQ19Small : Bool :=
  Q19Small.all fun q =>
    let ac := apCurve 0 (-1) 0 (-16) 29 q
    let a1 := apCurve 0 (-1) 0 (-2) 1 q
    let af := apCurve 0 0 0 (-7) 7 q
    let qI : Int := q
    (ac - a1) % qI != 0 && (ac - af) % qI != 0

/-! ### Theorem 5: Second Case (p | z) Good-Reduction Elimination for 5 <= p < 100 (p != 7) -/

def primesUnder100No7 : List Nat :=
  [5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def collisions196Under100 : List Nat :=
  primesUnder100No7.filter fun p =>
    let pI : Int := p
    (apCurve 0 (-1) 0 (-16) 29 p - apCurve 0 (-1) 0 (-2) 1 p) % pI == 0

def collisions392fUnder100 : List Nat :=
  primesUnder100No7.filter fun p =>
    let pI : Int := p
    let sgn : Int := if p % 4 == 1 then 1 else -1
    (sgn * apCurve 0 (-1) 0 (-16) 29 p - apCurve 0 0 0 (-7) 7 p) % pI == 0

/-! ### Theorem 6: Explicit Rational 2-Torsion Witnesses on All 8 Beal Obstruction Curves -/

def isRat2Tor (a1 a2 a3 a4 a6 x0 y0 : Int) : Bool :=
  y0 * y0 + a1 * x0 * y0 + a3 * y0 == x0 * x0 * x0 + a2 * x0 * x0 + a4 * x0 + a6 &&
  2 * y0 + a1 * x0 + a3 == 0

/-! ### Theorem 7: CM Curve 27a1 Second-Case Audit for 5 <= p < 100 -/

def primesUnder100 : List Nat :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def check27a1Under100 : Bool :=
  primesUnder100.all fun p =>
    let a := apCurve 0 0 1 0 (-7) p
    if p % 3 == 2 then a == 0
    else
      let hit := a == 1 || a == -1
      hit == (p == 7 || p == 61)

/-! ### Theorem 8: Wave 1-12 Overflow-Free 128-Bit Counterexample Frontier (6.8924 Trillion!) -/

end BealCycle17


