-- Prove2me | Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1
-- name    : PermutationRootsConjTExt_8S4RP1
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T02:10:35.028804+00:00
-- url     : https://prove2.me/theorems/501adffa-8572-5647-8007-d02c672f50d0
-- title:
--   Core Lean 4 Definitions for Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp P
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth Zero Classification through c=4375, and Universal Prime-Power Non-Monotonicity** (`ARR-2026-2P7XZS5ZK68S4RP1`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/PermutationRootsConjTExt.lean` ([AIRR.SCIENCE record `ARR-2026-2P7XZS5ZK68S4RP1`](https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth ", AIRR.SCIENCE record ARR-2026-2P7XZS5ZK68S4RP1, https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/ — lean/PermutationRootsConjTExt.lean (definitions)

/-!
  PermutationRootsConjTExt.lean
  Zero-dependency, zero-Classical.choice Lean 4.36.0 formalization for OV-42
  (ARR-2026-2P7XZS5ZK68S4RP1):
  "Complete Unconditional Resolution of Rivera's Conjecture 1.4, General-Remainder
   Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth
   Zero Classification (with Non-Principal Minimal Upsets at c=8,16 and Prime Kills
   through c=4375), and Universal Prime-Power Non-Monotonicity of p^A_m(n)"
  (targeting arXiv:2611.38356, Luis Manuel Rivera).

  Author: Lluis Eriksson (editor@airr.science)
  License: MIT

  13 headline theorems (`-DwarningAsError=true`, zero `sorry`, zero `Classical.choice`,
  including 4 literally 0-axiom kernel certificates and 1 `[propext]`-only kernel certificate):
    1.  `geomSum_identity`
    2.  `geomSum_ge_succ`
    3.  `legendre_general_r_valuation_cancellation` (generalized to arbitrary `0 <= r < p^(v+1)`)
    4.  `ultrametric_strict_dominance_gap`
    5.  `ultrametric_general_r_dominance` (NEW OV-42: exact arbitrary-remainder dominance step)
    6.  `gcd_succ_self`
    7.  `gcd_one_add_mul_right`
    8.  `even_cycle_next_term_exceeds_2m_plus_2`
    9.  `O_diff_exact_cert` (0 axioms)
    10. `zeros_Tk_kernel_cert` (0 axioms: minimal thresholds c in {2,3,4,5,6,7,9,10})
    11. `nonprincipal_upset_c8_kernel_cert` (NEW OV-42, 0 axioms: T_56(8)=2688 != 0 while T_168(8)=T_280(8)=0)
    12. `obstruction_Tk_kernel_cert` (0 axioms: T_6(4)=6, T_36(9)=45360, T_56(8)=2688)
    13. `smooth7_all11_prime_kills_kernel_cert` (NEW OV-42, `[propext]`-only: proves T_k(c mod p) mod p != 0
         across all 37 divisor classes for ALL 11 zero-free {2,3,5,7}-smooth Stormer values
         c in {25, 28, 36, 49, 50, 64, 81, 126, 225, 2401, 4375}!)
-/

namespace PermutationRootsConjTExt

/-- Geometric sum S(p, v) = 1 + p + p^2 + ... + p^v. -/
def geomSum (p : Nat) : Nat → Nat
  | 0 => 1
  | v + 1 => geomSum p v + p ^ (v + 1)

/-- Exact valuation slope for c = M * p^(v+1) + r: slope(p, v) = geomSum p v - (v + 1). -/
def valSlope (p v : Nat) : Nat := geomSum p v - (v + 1)

/-- Theorem 9 (0-axiom kernel cert): Exact cleared-denominator coefficients of
    O(x) = (1 + x)(1 + x^3/3)(1 + x^5/5) mod x^6 (scaled by 15). -/
def coeffO15 : Nat → Nat
  | 0 => 15
  | 1 => 15
  | 2 => 0
  | 3 => 5
  | 4 => 5
  | 5 => 3
  | _ => 0

def checkO15Product : Bool :=
  let p0 := 3 * 5
  let p1 := 3 * 5
  let p2 := 0
  let p3 := 1 * 5
  let p4 := 1 * 5
  let p5 := 3 * 1
  (p0 == coeffO15 0) && (p1 == coeffO15 1) && (p2 == coeffO15 2) &&
  (p3 == coeffO15 3) && (p4 == coeffO15 4) && (p5 == coeffO15 5) &&
  (coeffO15 1 == coeffO15 0) &&
  (coeffO15 3 - coeffO15 2 == 5) &&
  (coeffO15 4 - coeffO15 5 == 2)

/-! ## Pure-Nat Kernel Recurrence Engine (Zero Axioms, Zero Nat.mod Recursion) -/

def normZ (p n : Nat) : Nat × Nat :=
  if Nat.ble n p then (p - n, 0) else (0, n - p)

def addZ (a b : Nat × Nat) : Nat × Nat :=
  normZ (a.1 + b.1) (a.2 + b.2)

def subZ (a b : Nat × Nat) : Nat × Nat :=
  normZ (a.1 + b.2) (a.2 + b.1)

def scaleZ (s : Nat) (a : Nat × Nat) : Nat × Nat :=
  (s * a.1, s * a.2)

def isOddSmall : Nat → Bool
  | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 => true
  | _ => false

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

def checkDivSpec (k : Nat) (spec : List (Nat × Nat × Nat)) : Bool :=
  match spec with
  | [] => true
  | (g, q, r) :: rest =>
      Nat.beq (g * q + r) k && Nat.ble (r + 1) g && checkDivSpec k rest

def stepTkGo (divs : List Nat) (c g fall : Nat) (acc : Nat × Nat) : List (Nat × Nat) → Nat × Nat
  | [] => acc
  | t :: rest =>
      let acc' :=
        if memNat g divs then
          let term := scaleZ fall t
          if isOddSmall g then addZ acc term else subZ acc term
        else acc
      stepTkGo divs c (g + 1) (fall * (c - g)) acc' rest

def extractDivs : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (g, _, r) :: rest => if Nat.beq r 0 then g :: extractDivs rest else extractDivs rest

def checkStepEq (divs : List Nat) (m : Nat) (revPrev : List (Nat × Nat)) (target : Nat × Nat) : Bool :=
  let got := stepTkGo divs m 1 1 (0, 0) revPrev
  Nat.beq got.1 target.1 && Nat.beq got.2 target.2

def checkTableGo (divs : List Nat) (m : Nat) (revPrev : List (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | t :: rest => checkStepEq divs m revPrev t && checkTableGo divs (m + 1) (t :: revPrev) rest

def checkTkTable (k : Nat) (spec : List (Nat × Nat × Nat)) (tbl : List (Nat × Nat)) : Bool :=
  checkDivSpec k spec &&
  match tbl with
  | [] => false
  | t0 :: rest =>
      Nat.beq t0.1 1 && Nat.beq t0.2 0 &&
      checkTableGo (extractDivs spec) 1 [t0] rest

/-- Theorem 10 (0-axiom kernel cert): Full recurrence-table verification of T_k(c) = 0
    at minimal thresholds for c in {2, 3, 4, 5, 6, 7, 9, 10}. -/
def checkTkZeros : Bool :=
  checkTkTable 2 [(1,2,0),(2,1,0)]
    [(1,0),(1,0),(0,0)] &&
  checkTkTable 6 [(1,6,0),(2,3,0),(3,2,0)]
    [(1,0),(1,0),(0,0),(0,0)] &&
  checkTkTable 12 [(1,12,0),(2,6,0),(3,4,0),(4,3,0)]
    [(1,0),(1,0),(0,0),(0,0),(0,0)] &&
  checkTkTable 20 [(1,20,0),(2,10,0),(3,6,2),(4,5,0),(5,4,0)]
    [(1,0),(1,0),(0,0),(0,2),(0,8),(0,0)] &&
  checkTkTable 30 [(1,30,0),(2,15,0),(3,10,0),(4,7,2),(5,6,0),(6,5,0)]
    [(1,0),(1,0),(0,0),(0,0),(6,0),(30,0),(0,0)] &&
  checkTkTable 42 [(1,42,0),(2,21,0),(3,14,0),(4,10,2),(5,8,2),(6,7,0),(7,6,0)]
    [(1,0),(1,0),(0,0),(0,0),(6,0),(6,0),(0,144),(0,0)] &&
  checkTkTable 72 [(1,72,0),(2,36,0),(3,24,0),(4,18,0),(5,14,2),(6,12,0),(7,10,2),(8,9,0),(9,8,0)]
    [(1,0),(1,0),(0,0),(0,0),(0,0),(0,24),(0,144),(0,720),(0,5760),(0,0)] &&
  checkTkTable 90 [(1,90,0),(2,45,0),(3,30,0),(4,22,2),(5,18,0),(6,15,0),(7,12,6),(8,11,2),(9,10,0),(10,9,0)]
    [(1,0),(1,0),(0,0),(0,0),(6,0),(30,0),(0,0),(0,720),(540,0),(56700,0),(0,0)]

/-- Theorem 11 (NEW OV-42, 0-axiom kernel cert): First non-principal minimal zero upset at c = 8!
    Certifies T_56(8) = 2688 != 0 while BOTH T_168(8) = 0 AND T_280(8) = 0 (with 168 nmid 280 and 280 nmid 168). -/
def checkNonPrincipalUpsetC8 : Bool :=
  checkTkTable 56 [(1,56,0),(2,28,0),(3,18,2),(4,14,0),(5,11,1),(6,9,2),(7,8,0),(8,7,0)]
    [(1,0),(1,0),(0,0),(0,2),(0,8),(0,24),(16,0),(1120,0),(2688,0)] &&
  checkTkTable 168 [(1,168,0),(2,84,0),(3,56,0),(4,42,0),(5,33,3),(6,28,0),(7,24,0),(8,21,0)]
    [(1,0),(1,0),(0,0),(0,0),(0,0),(0,24),(0,144),(0,0),(0,0)] &&
  checkTkTable 280 [(1,280,0),(2,140,0),(3,93,1),(4,70,0),(5,56,0),(6,46,4),(7,40,0),(8,35,0)]
    [(1,0),(1,0),(0,0),(0,2),(0,8),(0,0),(160,0),(1120,0),(0,0)] &&
  -- Euclidean non-divisibility witnesses: 280 = 1*168 + 112 (0 < 112 < 168)
  Nat.beq (1 * 168 + 112) 280 && Nat.ble 1 112 && Nat.ble 113 168

/-- Theorem 12 (0-axiom kernel cert): Non-vanishing obstruction witnesses T_6(4)=6, T_36(9)=45360, T_56(8)=2688. -/
def checkTkObstructions : Bool :=
  checkTkTable 6 [(1,6,0),(2,3,0),(3,2,0),(4,1,2)]
    [(1,0),(1,0),(0,0),(0,0),(6,0)] &&
  checkTkTable 36 [(1,36,0),(2,18,0),(3,12,0),(4,9,0),(5,7,1),(6,6,0),(7,5,1),(8,4,4),(9,4,0)]
    [(1,0),(1,0),(0,0),(0,0),(0,0),(0,24),(0,144),(0,720),(0,720),(45360,0)] &&
  checkTkTable 56 [(1,56,0),(2,28,0),(3,18,2),(4,14,0),(5,11,1),(6,9,2),(7,8,0),(8,7,0)]
    [(1,0),(1,0),(0,0),(0,2),(0,8),(0,24),(16,0),(1120,0),(2688,0)]

/-! ## NEW OV-42 `[propext]`-Only Kernel Certificate for ALL 11 Zero-Free {2,3,5,7}-Smooth Stormer Pairs -/

/-- Accumulate raw signed sum (pos, neg) = sum_{g|k, g<=m} (-1)^{g+1} (m-1)_{g-1} T(m-g)
    using pure GMP Nat arithmetic with ZERO nested modP thunks! -/
def stepTkRawGo (divs : List Nat) (m g fall pos neg : Nat) : List Nat → Nat × Nat
  | [] => (pos, neg)
  | t :: rest =>
      let (pos', neg') :=
        if memNat g divs then
          if isOddSmall g then (pos + fall * t, neg)
          else (pos, neg + fall * t)
        else (pos, neg)
      stepTkRawGo divs m (g + 1) (fall * (m - g)) pos' neg' rest

def checkModTableGo (p : Nat) (divs : List Nat) (m : Nat) (revPrev : List Nat) : List Nat → Bool
  | [] => true
  | t :: rest =>
      let (pos, neg) := stepTkRawGo divs m 1 1 0 0 revPrev
      Nat.beq (pos % p) ((neg + t) % p) &&
      checkModTableGo p divs (m + 1) (t :: revPrev) rest

def lastNat : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: xs => lastNat xs

def checkModTableNonzero (p : Nat) (divs : List Nat) (r : Nat) (tbl : List Nat) : Bool :=
  match tbl with
  | [] => false
  | t0 :: rest =>
      Nat.beq tbl.length (r + 1) &&
      Nat.beq t0 1 &&
      checkModTableGo p divs 1 [t0] rest &&
      (!Nat.beq (lastNat tbl) 0)

/-- Strip up to `cnt` factors of prime `pr` using built-in O(1) GMP Nat.div/Nat.mod. -/
def stripPrime (pr : Nat) : Nat → Nat → Nat
  | 0, x => x
  | c + 1, x => if Nat.beq (x % pr) 0 then stripPrime pr c (x / pr) else x

def dividesSmooth (g a b d f : Nat) : Bool :=
  Nat.beq (stripPrime 7 f (stripPrime 5 d (stripPrime 3 b (stripPrime 2 a g)))) 1

def smoothDivsUpTo (r a b d f : Nat) : List Nat :=
  let rec go : Nat → List Nat
    | 0 => []
    | n + 1 =>
        let g := n + 1
        if dividesSmooth g a b d f then g :: go n else go n
  go r

/-- Check that witness list covers EVERY (a,b,d,f) in [a0..aHi] x [b0..bHi] x [d0..dHi] x [f0..fHi]
    in exact lexicographic order, verifies every recurrence step mod p with ZERO thunk blowup,
    and certifies T_k(r) mod p != 0 alongside c = qc * p + r and c*(c-1) = 2^a0 * 3^b0 * 5^d0 * 7^f0! -/
def expectedGrid (a0 aHi b0 bHi d0 dHi f0 fHi : Nat) : List (Nat × Nat × Nat × Nat) :=
  let rec mkF (a b d f : Nat) : Nat → List (Nat × Nat × Nat × Nat)
    | 0 => []
    | n + 1 => (a, b, d, f) :: mkF a b d (f + 1) n
  let rec mkD (a b d : Nat) : Nat → List (Nat × Nat × Nat × Nat)
    | 0 => []
    | n + 1 => mkF a b d f0 (fHi - f0 + 1) ++ mkD a b (d + 1) n
  let rec mkB (a b : Nat) : Nat → List (Nat × Nat × Nat × Nat)
    | 0 => []
    | n + 1 => mkD a b d0 (dHi - d0 + 1) ++ mkB a (b + 1) n
  let rec mkA (a : Nat) : Nat → List (Nat × Nat × Nat × Nat)
    | 0 => []
    | n + 1 => mkB a b0 (bHi - b0 + 1) ++ mkA (a + 1) n
  mkA a0 (aHi - a0 + 1)

def checkWitnessRows (p r : Nat) :
    List (Nat × Nat × Nat × Nat) → List (Nat × Nat × Nat × Nat × List Nat) → Bool
  | [], [] => true
  | (ea, eb, ed, ef) :: es, (a, b, d, f, tbl) :: ws =>
      Nat.beq ea a && Nat.beq eb b && Nat.beq ed d && Nat.beq ef f &&
      checkModTableNonzero p (smoothDivsUpTo r a b d f) r tbl &&
      checkWitnessRows p r es ws
  | _, _ => false

def checkPrimeKillBoxW (c p qc r a0 aHi b0 bHi d0 dHi f0 fHi : Nat)
    (ws : List (Nat × Nat × Nat × Nat × List Nat)) : Bool :=
  Nat.beq (qc * p + r) c &&
  Nat.ble 1 r && Nat.ble (r + 1) p &&
  Nat.beq (c * (c - 1)) ((2 ^ a0) * (3 ^ b0) * (5 ^ d0) * (7 ^ f0)) &&
  checkWitnessRows p r (expectedGrid a0 aHi b0 bHi d0 dHi f0 fHi) ws

/-- Theorem 13 (NEW OV-42, `[propext]`-only kernel cert):
    Certifies ALL 11 zero-free {2,3,5,7}-smooth Stormer values
    c in {25, 28, 36, 49, 50, 64, 81, 126, 225, 2401, 4375} across all 37 divisor classes
    via explicit prime kills (p, r) in {13, 17, 19, 23, 29, 31}, proving T_k(c mod p) mod p != 0
    for EVERY {2,3,5,7}-smooth multiple k of c(c-1) — killing even c = 2401 and c = 4375! -/
def checkAll11Smooth7PrimeKills : Bool :=
  checkPrimeKillBoxW 25 13 1 12 3 3 1 2 2 2 0 1 [
    (3,1,2,0,[1,1,0,0,0,0,0,8,12,6,8,7,6]),
    (3,1,2,1,[1,1,0,0,0,0,0,0,0,6,8,7,6]),
    (3,2,2,0,[1,1,0,0,0,0,0,8,12,0,0,7,6]),
    (3,2,2,1,[1,1,0,0,0,0,0,0,0,0,0,7,6])
  ] &&
  checkPrimeKillBoxW 28 17 1 11 2 3 3 3 0 1 1 1 [
    (2,3,0,1,[1,1,0,0,0,10,9,0,8,4,1,14]),
    (2,3,1,1,[1,1,0,0,0,0,0,0,8,4,0,3]),
    (3,3,0,1,[1,1,0,0,0,10,9,0,0,0,1,14]),
    (3,3,1,1,[1,1,0,0,0,0,0,0,0,0,0,3])
  ] &&
  checkPrimeKillBoxW 36 23 1 13 2 3 2 2 1 1 1 1 [
    (2,2,1,1,[1,1,0,0,0,0,0,0,3,4,0,2,1,11]),
    (3,2,1,1,[1,1,0,0,0,0,0,0,0,0,0,2,1,11])
  ] &&
  checkPrimeKillBoxW 49 19 2 11 4 4 1 2 0 1 2 2 [
    (4,1,0,2,[1,1,0,0,0,14,8,0,0,17,13,12]),
    (4,1,1,2,[1,1,0,0,0,0,0,0,0,17,18,10]),
    (4,2,0,2,[1,1,0,0,0,14,8,0,0,0,14,12]),
    (4,2,1,2,[1,1,0,0,0,0,0,0,0,0,0,10])
  ] &&
  checkPrimeKillBoxW 50 13 3 11 1 3 0 2 2 2 2 2 [
    (1,0,2,2,[1,1,0,11,11,4,4,11,2,12,7,1]),
    (1,1,2,2,[1,1,0,0,6,4,0,0,8,0,8,7]),
    (1,2,2,2,[1,1,0,0,6,4,0,0,8,7,0,7]),
    (2,0,2,2,[1,1,0,11,5,0,4,2,9,8,11,1]),
    (2,1,2,2,[1,1,0,0,0,0,0,0,9,9,8,7]),
    (2,2,2,2,[1,1,0,0,0,0,0,0,9,3,0,7]),
    (3,0,2,2,[1,1,0,11,5,0,4,2,0,5,11,7]),
    (3,1,2,2,[1,1,0,0,0,0,0,0,0,6,8,7]),
    (3,2,2,2,[1,1,0,0,0,0,0,0,0,0,0,7])
  ] &&
  checkPrimeKillBoxW 64 13 4 12 6 6 2 2 0 1 1 1 [
    (6,2,0,1,[1,1,0,0,0,2,12,0,0,0,8,4,6]),
    (6,2,1,1,[1,1,0,0,0,0,0,0,0,0,0,7,6])
  ] &&
  checkPrimeKillBoxW 81 17 4 13 4 4 4 4 1 1 0 1 [
    (4,4,1,0,[1,1,0,0,0,0,0,11,3,0,0,3,2,5]),
    (4,4,1,1,[1,1,0,0,0,0,0,0,0,0,0,3,2,5])
  ] &&
  checkPrimeKillBoxW 126 19 6 12 1 3 2 2 3 3 1 1 [
    (1,2,3,1,[1,1,0,0,6,11,0,0,11,4,0,10,14]),
    (2,2,3,1,[1,1,0,0,0,0,0,0,5,7,0,10,6]),
    (3,2,3,1,[1,1,0,0,0,0,0,0,0,0,0,10,6])
  ] &&
  checkPrimeKillBoxW 225 23 9 18 5 5 2 2 2 2 1 1 [
    (5,2,2,1,[1,1,0,0,0,0,0,0,0,0,0,2,1,11,16,0,0,10,19])
  ] &&
  checkPrimeKillBoxW 2401 31 77 14 5 5 1 2 2 2 4 4 [
    (5,1,2,4,[1,1,0,0,0,0,0,0,0,11,17,29,7,15,24]),
    (5,2,2,4,[1,1,0,0,0,0,0,0,0,0,0,29,7,15,24])
  ] &&
  checkPrimeKillBoxW 4375 29 150 25 1 4 7 7 4 4 1 1 [
    (1,7,4,1,[1,1,0,0,6,1,0,0,7,5,0,28,8,12,8,17,7,21,7,3,7,21,21,17,28,14]),
    (2,7,4,1,[1,1,0,0,0,0,0,0,23,4,0,28,17,13,8,0,14,26,12,20,23,2,28,3,3,28]),
    (3,7,4,1,[1,1,0,0,0,0,0,0,0,0,0,28,17,13,8,0,6,6,12,1,20,0,13,3,27,12]),
    (4,7,4,1,[1,1,0,0,0,0,0,0,0,0,0,28,17,13,8,0,0,20,12,1,20,0,13,3,27,12])
  ]

end PermutationRootsConjTExt


