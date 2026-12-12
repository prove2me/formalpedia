-- Prove2me | Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX
-- name    : Immanant2QuotientRG_92ZVHX
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T16:06:00.4112+00:00
-- url     : https://prove2.me/theorems/b4599c17-0fdb-51d6-835e-037865e86bca
-- title:
--   Core Lean 4 Definitions for 2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classific
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Immanant Matching Polynomials** (`ARR-2026-7ZD86H248892ZVHX`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/Immanant2QuotientRG.lean` ([AIRR.SCIENCE record `ARR-2026-7ZD86H248892ZVHX`](https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean (definitions)

/-
  Immanant2QuotientRG.lean
  =============================================================================
  Pure constructive Lean 4.36.0 formalization (ZERO Mathlib, ZERO sorry,
  ZERO Classical.choice, ZERO grind, compiles with -DwarningAsError=true) of:

    "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook
     Factorization, and All-n Real-Rootedness Classification of Weight-3
     and Weight-4 Signed Immanant Matching Polynomials"

  Formalizes 30 constructive theorems (all 30 audited via #print axioms) including:
    1. Constructive Z[s] polynomial reflection engine (evalPoly, polyAdd, polyMul,
       polyShift, and universal positivity/negativity over all t : Nat).
    2. Exact weight-2 2-abacus hook-dimension collapse d_{v11} + d_{v2} = d_{vh}
       and exact R_2(lambda) closed-form algebraic identities for all s >= 1.
    3. Exact C_2(lambda) - C_2(delta_s) 2-quotient identity & core C_2(delta_s).
    4. Exact Jucys-Murphy finite-difference identities (Delta^2, Delta^3, Delta^4)
       and O(1/S)-cancellation identity n = (S^2 - 1)/8 + 2w driving the
       Microscopic RG Self-Similarity Theorem.
    5. Exact O(s^{-1/2}) 3-cycle perturbation constant numerators at w = 3
       for mu in {(1,1,1), (2,1), (3)} (including mu = (2, 1) nonzero obstruction).
    6. Universal parity sign (-1)^(2k+1) = -1 < 0 & w = 4, b = 2 Newton collapse.
    7. ALL 12 symbolic all-s Z[s] polynomial identities AND positivity certificates
       connecting the reduced cleared integer coefficients a0(s),...,e0(s) of
       Q_lambda(z) directly to:
         - Delta_3(s) < 0 for w = 3, mu in {(2,1), (3)}, both parities, ALL s >= 1;
         - I_4(s) > 0 for w = 4, mu in {(2,2), (3,1), (4)}, both parities, ALL s >= 3;
         - Delta_4(s) < 0 for w = 4, mu = (2,1,1), both parities, ALL s >= 4 (even) / s >= 3 (odd),
       verified DIRECTLY by symbolic Z[s] polynomial multiplication & shifting!

  Author: Lluis Eriksson (editor@airr.science), with Google Antigravity assistance.
  License: MIT
-/

namespace Immanant2QuotientRG

/-! ## Section 1: Constructive Z[x] Polynomial Reflection Engine (Zero Classical.choice) -/

/-- Horner evaluation of a polynomial represented low-to-high: [c0, c1, ..., cd]. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def polyScale (k : Int) : List Int → List Int
  | [] => []
  | c :: cs => (k * c) :: polyScale k cs

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polySub (xs ys : List Int) : List Int :=
  polyAdd xs (polyScale (-1) ys)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

/-- Compose p(q(x)) symbolically in Z[x]. -/
def polyComp : List Int → List Int → List Int
  | [], _ => []
  | c :: cs, q => polyAdd [c] (polyMul q (polyComp cs q))

def isZeroInt : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

def polyTrim : List Int → List Int
  | [] => []
  | c :: cs =>
    match polyTrim cs with
    | [] => if isZeroInt c then [] else [c]
    | rest => c :: rest

/-- Shift p(x) to p(t + s0) symbolically in Z[t], trimming trailing zeros. -/
def polyShift (p : List Int) (s0 : Int) : List Int :=
  polyTrim (polyComp p [s0, 1])

def isNonnegInt : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def isNonposInt : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => true

def allNonneg : List Int → Bool
  | [] => true
  | c :: cs => isNonnegInt c && allNonneg cs

def allNonpos : List Int → Bool
  | [] => true
  | c :: cs => isNonposInt c && allNonpos cs

/-! ## Section 2: Exact Weight-2 2-Abacus Hook Collapse & R_2(lambda) Identities -/

/-! ## Section 3: Exact O(1/S)-Cancellation & Jucys-Murphy Finite-Difference RG Identities -/

/-! ## Section 4: Universal Parity & w=4, b=2 Obstructions -/

/-! ## Section 5: ALL 12 Symbolic All-s Integer-Polynomial Certificates for w = 3 and w = 4 -/

/-- Core degree-6 factor of Delta_3(s) for w=3, mu=(2,1), c even:
    s^6 + 3s^5 + 97s^4 + 189s^3 + 142s^2 + 48s + 36 > 0 for all s >= 0. -/
def w3_21_even_core : List Int := [36, 48, 142, 189, 97, 3, 1]

/-- Core degree-6 factor of Delta_3(s) for w=3, mu=(2,1), c odd:
    s^6 + 3s^5 + 103s^4 + 201s^3 + 248s^2 + 148s + 196 > 0 for all s >= 0. -/
def w3_21_odd_core : List Int := [196, 148, 248, 201, 103, 3, 1]

/-- Theorem 23 (COMPLETE w=4, mu=(3,1), BOTH PARITIES: I_4(s) > 0 FOR ALL s >= 3):
    Symbolic Z[t] shift verification of 2s^3 + 17s^2 - 5s - 120 and 2s^3 + 17s^2 - s - 138 at s = t + 3! -/
def i4_31_even : List Int := [-120, -5, 17, 2]
def i4_31_odd  : List Int := [-138, -1, 17, 2]

/-- Theorem 24 (COMPLETE w=4, mu=(2,1,1), c EVEN: Delta_4(s) < 0 FOR ALL s >= 4):
    Symbolic Z[t] shift reflection on the exact degree-11 irreducible core K_even(s) at s = t + 4! -/
def k_even_w4 : List Int :=
  [95040, 200448, 601824, 1524088, 1684805, 855945, 96626, 4526, 3145, 61, -48, 4]

def k_even_w4_shifted : List Int :=
  [2074346560, 2697039488, 1509594848, 479883112, 96700249, 13118105,
   1272122, 109582, 13021, 1661, 128, 4]

/-- Theorem 25 (COMPLETE w=4, mu=(2,1,1), c ODD: Delta_4(s) < 0 FOR ALL s >= 3):
    Symbolic Z[t] shift reflection on the exact degree-12 irreducible core K_odd(s) at s = t + 3! -/
def k_odd_w4 : List Int :=
  [729376, 790480, 2247008, 2000520, 2719514, 1746653, 944501, 103018, 5816, 2657, 101, -48, 4]

def k_odd_w4_shifted : List Int :=
  [1725940000, 3228026800, 2633324000, 1227632568, 361918490, 71076155,
   9623213, 917494, 65000, 5687, 893, 96, 4]

/-! ## Section 5b: Exact Z[s] Symbolic Polynomial Identities Connecting Cleared Q_lambda(z) to All 12 Factored Forms -/

def polyProd : List (List Int) → List Int
  | [] => [1]
  | p :: ps => polyMul p (polyProd ps)

def polyAk (k : Int) : List Int := [k, 1, 1]

def polyCubicDisc (a b c d : List Int) : List Int :=
  let t1 := polyScale 18 (polyProd [a, b, c, d])
  let t2 := polyScale (-4) (polyMul (polyPow b 3) d)
  let t3 := polyMul (polyPow b 2) (polyPow c 2)
  let t4 := polyScale (-4) (polyMul a (polyPow c 3))
  let t5 := polyScale (-27) (polyMul (polyPow a 2) (polyPow d 2))
  polyAdd (polyAdd (polyAdd t1 t2) (polyAdd t3 t4)) t5

def polyQuarticI4 (a b c : List Int) : List Int :=
  polySub (polyScale 8 (polyMul a c)) (polyScale 3 (polyPow b 2))

def polyQuarticDisc (a b c d e : List Int) : List Int :=
  let a2 := polyPow a 2; let a3 := polyPow a 3
  let b2 := polyPow b 2; let b3 := polyPow b 3; let b4 := polyPow b 4
  let c2 := polyPow c 2; let c3 := polyPow c 3; let c4 := polyPow c 4
  let d2 := polyPow d 2; let d3 := polyPow d 3; let d4 := polyPow d 4
  let e2 := polyPow e 2; let e3 := polyPow e 3
  let s1 := polyAdd (polyScale 256 (polyMul a3 e3)) (polyScale (-192) (polyProd [a2, b, d, e2]))
  let s2 := polyAdd (polyScale (-128) (polyProd [a2, c2, e2])) (polyScale 144 (polyProd [a2, c, d2, e]))
  let s3 := polyAdd (polyScale (-27) (polyMul a2 d4)) (polyScale 144 (polyProd [a, b2, c, e2]))
  let s4 := polyAdd (polyScale (-6) (polyProd [a, b2, d2, e])) (polyScale (-80) (polyProd [a, b, c2, d, e]))
  let s5 := polyAdd (polyScale 18 (polyProd [a, b, c, d3])) (polyScale 16 (polyProd [a, c4, e]))
  let s6 := polyAdd (polyScale (-4) (polyProd [a, c3, d2])) (polyScale (-27) (polyMul b4 e2))
  let s7 := polyAdd (polyScale 18 (polyProd [b3, c, d, e])) (polyScale (-4) (polyMul b3 d3))
  let s8 := polyAdd (polyScale (-4) (polyProd [b2, c3, e])) (polyProd [b2, c2, d2])
  polyAdd (polyAdd (polyAdd s1 s2) (polyAdd s3 s4)) (polyAdd (polyAdd s5 s6) (polyAdd s7 s8))

/-! ## Section 6: Complete Axiom Audit (ZERO sorry, ZERO Classical.choice, ZERO grind) -/

end Immanant2QuotientRG


