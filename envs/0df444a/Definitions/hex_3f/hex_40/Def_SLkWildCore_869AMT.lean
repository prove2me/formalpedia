-- Prove2me | Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT
-- name    : SLkWildCore_869AMT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T21:15:01.703749+00:00
-- url     : https://prove2.me/theorems/3f40a2c2-326e-56c7-a6d3-ee954e1d82f6
-- title:
--   Core Lean 4 Definitions for Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase Transition** (`ARR-2026-2CENJW9FJX869AMT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SLkWildCore.lean` ([AIRR.SCIENCE record `ARR-2026-2CENJW9FJX869AMT`](https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean (definitions)

/-
  SLkWildCore.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, zero grind, zero custom axioms)
  for Frontier F13:
  "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings:
   Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions,
   and the Rank-3 Phase Transition"
-/

namespace SLkWildCore

-- ============================================================================
-- Section 1: Exact 2x2 and 3x3 Determinants & Desnanot-Jacobi Identities
-- ============================================================================

def det2 (a b c d : Int) : Int := a * d - b * c

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

-- ============================================================================
-- Section 2: Complete 20-Charge Discharging Formalization of the 2/5 Bound
-- ============================================================================

/-- The 8-cycle neighborhood (N, NE, E, SE, S, SW, W, NW) around a vertex x not in W. -/
structure C8Config where
  n  : Bool
  ne : Bool
  e  : Bool
  se : Bool
  s  : Bool
  sw : Bool
  w  : Bool
  nw : Bool
  deriving DecidableEq

/-- Orthogonal independence of W restricted to the 8-cycle around x:
    no diagonal neighbor in W may be orthogonally adjacent to an orthogonal neighbor in W. -/
def C8Config.orthIndep (c : C8Config) : Bool :=
  !(c.n && c.ne) && !(c.ne && c.e) && !(c.e && c.se) && !(c.se && c.s) &&
  !(c.s && c.sw) && !(c.sw && c.w) && !(c.w && c.nw) && !(c.nw && c.n)

def bNat (b : Bool) : Nat := if b then 1 else 0

/-- Maximum integer charge (scaled by 20) received by a vertex x not in W:
    - 2 from each orthogonal neighbor in W;
    - +1 from an orthogonal neighbor w in W only if at least one of the two orthogonal
      neighbors of x adjacent to w is NOT in W (so x can serve as v_1 or v_2 for w);
    - 2 from each diagonal neighbor in W. -/
def C8Config.maxIncomingCharge (c : C8Config) : Nat :=
  let orthBase := 2 * (bNat c.n + bNat c.e + bNat c.s + bNat c.w)
  let orthRelay :=
    bNat (c.n && (!c.w || !c.e)) +
    bNat (c.e && (!c.n || !c.s)) +
    bNat (c.s && (!c.e || !c.w)) +
    bNat (c.w && (!c.s || !c.n))
  let diagRecv := 2 * (bNat c.ne + bNat c.se + bNat c.sw + bNat c.nw)
  orthBase + orthRelay + diagRecv

-- ============================================================================
-- Section 3: Universal SL_2 Building Blocks & Exact Z/NZ Threshold (N = 30)
-- ============================================================================

def v5 (d : Nat) : Int :=
  match d % 5 with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | _ => -1

def checkV5 : Bool :=
  (List.range 5).all fun d =>
    let d2 := det2 (v5 d) (v5 (d + 4)) (v5 (d + 1)) (v5 d)
    let d3 := det3 (v5 d) (v5 (d + 4)) (v5 (d + 3))
                   (v5 (d + 1)) (v5 d) (v5 (d + 4))
                   (v5 (d + 2)) (v5 (d + 1)) (v5 d)
    let exp3 : Int := if d == 0 || d == 2 then -1 else 0
    d2 == 1 && d3 == exp3

def w5Mod30 (d : Nat) : Int :=
  match d % 5 with
  | 0 => 14
  | 1 => 9
  | 2 => 10
  | 3 => 21
  | _ => 5

def checkW5Mod30 : Bool :=
  (List.range 5).all fun d =>
    let d2 := det2 (w5Mod30 d) (w5Mod30 (d + 4)) (w5Mod30 (d + 1)) (w5Mod30 d) % 30
    let d3 := det3 (w5Mod30 d) (w5Mod30 (d + 4)) (w5Mod30 (d + 3))
                   (w5Mod30 (d + 1)) (w5Mod30 d) (w5Mod30 (d + 4))
                   (w5Mod30 (d + 2)) (w5Mod30 (d + 1)) (w5Mod30 d) % 30
    d2 == 1 && d3 != 0

def v20 (d : Nat) : Int :=
  let half :=
    match d % 10 with
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => 0
    | 5 => 1 | 6 => 0 | 7 => -1 | 8 => 1 | _ => 1
  if (d % 20) < 10 then half else -half

def checkV20 : Bool :=
  (List.range 20).all fun r =>
    let d2 := det2 (v20 r) (v20 (r + 3)) (v20 (r + 1)) (v20 (r + 4))
    let d3 := det3 (v20 r) (v20 (r + 3)) (v20 (r + 6))
                   (v20 (r + 1)) (v20 (r + 4)) (v20 (r + 7))
                   (v20 (r + 2)) (v20 (r + 5)) (v20 (r + 8))
    let c := (r + 4) % 10
    let isWild := c == 0 || c == 2 || c == 4 || c == 6
    d2 == 1 && (if isWild then (d3 == 1 || d3 == -1) else d3 == 0)

def gq (i j : Nat) : Int :=
  match i % 4, j % 4 with
  | 0, 0 =>  1 | 0, 1 =>  0 | 0, 2 => -1 | 0, _ =>  0
  | 1, 0 =>  1 | 1, 1 =>  1 | 1, 2 =>  0 | 1, _ => -1
  | 2, 0 => -1 | 2, 1 =>  0 | 2, 2 =>  1 | 2, _ =>  0
  | _, 0 =>  0 | _, 1 => -1 | _, 2 =>  0 | _, _ =>  1

def checkGq : Bool :=
  (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let d2 := det2 (gq i j) (gq i (j + 1)) (gq (i + 1) j) (gq (i + 1) (j + 1))
      let d3 := det3 (gq i j) (gq i (j + 1)) (gq i (j + 2))
                     (gq (i + 1) j) (gq (i + 1) (j + 1)) (gq (i + 1) (j + 2))
                     (gq (i + 2) j) (gq (i + 2) (j + 1)) (gq (i + 2) (j + 2))
      let isWild := (i + 1) % 2 == 0 && (j + 1) % 2 == 1
      d2 == 1 && (if isWild then d3 == 1 else d3 == 0)

/-- Exact period-4 nilpotent checkerboard witness over Z/4Z achieving density 1/2 (all 32 even sites wild). -/
def z4Grid (i j : Nat) : Int :=
  if (i + j) % 2 == 0 then
    match ((i + j) / 2) % 4 with
    | 0 => 0 | 1 => 0 | _ => 2
  else
    let k := (i + 8 - j - 1) / 2
    if k % 2 == 0 then 1 else 3

def checkZ4Half : Bool :=
  (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      let d2 := det2 (z4Grid i j) (z4Grid i ((j + 1) % 8))
                     (z4Grid ((i + 1) % 8) j) (z4Grid ((i + 1) % 8) ((j + 1) % 8)) % 4
      let d3 := det3 (z4Grid i j) (z4Grid i ((j + 1) % 8)) (z4Grid i ((j + 2) % 8))
                     (z4Grid ((i + 1) % 8) j) (z4Grid ((i + 1) % 8) ((j + 1) % 8)) (z4Grid ((i + 1) % 8) ((j + 2) % 8))
                     (z4Grid ((i + 2) % 8) j) (z4Grid ((i + 2) % 8) ((j + 1) % 8)) (z4Grid ((i + 2) % 8) ((j + 2) % 8)) % 4
      let isEven := ((i + 1) + (j + 1)) % 2 == 0
      d2 == 1 && (if isEven then d3 == 2 else d3 == 0)

/-- Exhaustive arithmetic certification that NO modulus 2 <= N <= 29 satisfies 4*omega_1(N) + 5*omega_{>=2}(N) >= 10,
    confirming rho_max(SL_2; Z/NZ) <= 9/10 for all N < 30 and sharpness of N = 30. -/
def vpCount (n p : Nat) : Nat :=
  if p < 2 || n == 0 then 0
  else
    let rec go (fuel m acc : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel' + 1 => if m % p == 0 then go fuel' (m / p) (acc + 1) else acc
    go n n 0

def isPrimeNat (p : Nat) : Bool :=
  p >= 2 && (List.range p).all fun d => d < 2 || d * d > p || p % d != 0

def weightedWildScore10 (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc p =>
    if isPrimeNat p then
      let e := vpCount n p
      if e == 1 then acc + 4
      else if e >= 2 then acc + 5
      else acc
    else acc) 0

def checkAllNBelow30 : Bool :=
  (List.range 28).all fun idx =>
    let n := idx + 2
    weightedWildScore10 n <= 9

-- ============================================================================
-- Section 4: Higher-Rank SL_k Parity, Disjoint-Shift, & Finite-Rank Witnesses
-- ============================================================================

-- Exact 4x4 and 5x5 determinants for finite-rank witnesses (SL_3 and SL_4)
def det4 (m : Fin 4 → Fin 4 → Int) : Int :=
  let minor (c0 c1 c2 : Fin 4) : Int :=
    det3 (m 1 c0) (m 1 c1) (m 1 c2)
         (m 2 c0) (m 2 c1) (m 2 c2)
         (m 3 c0) (m 3 c1) (m 3 c2)
  m 0 0 * minor 1 2 3 - m 0 1 * minor 0 2 3 + m 0 2 * minor 0 1 3 - m 0 3 * minor 0 1 2

def det5 (m : Fin 5 → Fin 5 → Int) : Int :=
  let sub (skip : Fin 5) : Fin 4 → Fin 4 → Int :=
    fun r c =>
      let c' : Fin 5 := if c.val < skip.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩
      m ⟨r.val + 1, by omega⟩ c'
  m 0 0 * det4 (sub 0) - m 0 1 * det4 (sub 1) + m 0 2 * det4 (sub 2)
    - m 0 3 * det4 (sub 3) + m 0 4 * det4 (sub 4)

def toeplitz3 (f : Nat → Int) (P d : Nat) : Int :=
  det3 (f (d % P)) (f ((d + P - 1) % P)) (f ((d + P - 2) % P))
       (f ((d + 1) % P)) (f (d % P)) (f ((d + P - 1) % P))
       (f ((d + 2) % P)) (f ((d + 1) % P)) (f (d % P))

def toeplitz4 (f : Nat → Int) (P d : Nat) : Int :=
  det4 (fun r c => f ((d + r.val + P - c.val) % P))

def toeplitz5 (f : Nat → Int) (P d : Nat) : Int :=
  det5 (fun r c => f ((d + r.val + P - c.val) % P))

def v3_5 (d : Nat) : Int :=
  match d % 5 with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1 | _ => 1

def checkSL3P5 : Bool :=
  (List.range 5).all fun d =>
    let d3 := toeplitz3 v3_5 5 d
    let d4 := toeplitz4 v3_5 5 d
    let expWild := d == 0 || d == 1 || d == 3
    d3 == 1 && (if expWild then (d4 == 1 || d4 == -1) else d4 == 0)

def w3Mod6 (d : Nat) : Int :=
  match d % 5 with | 0 => 4 | 1 => 0 | 2 => 3 | 3 => 1 | _ => 5

def checkSL3Mod6 : Bool :=
  (List.range 5).all fun d =>
    let d3 := toeplitz3 w3Mod6 5 d % 6
    let d4 := toeplitz4 w3Mod6 5 d % 6
    d3 == 1 && d4 != 0

def v3_7 (d : Nat) : Int :=
  match d % 7 with | 2 => 1 | 5 => 1 | 6 => 1 | _ => 0

def checkV3_7 : Bool :=
  (List.range 7).all fun d =>
    let d3 := toeplitz3 v3_7 7 d
    let d4 := toeplitz4 v3_7 7 d
    let isTame := d == 2 || d == 5 || d == 6
    let exp4 : Int := if isTame then 0 else if (d + 3 + 1) % 2 == 0 then 1 else -1
    d3 == 1 && d4 == exp4

def v4_9 (d : Nat) : Int :=
  match d % 9 with | 3 => 1 | 7 => -1 | 8 => -1 | _ => 0

def checkV4_9 : Bool :=
  (List.range 9).all fun d =>
    let d4 := toeplitz4 v4_9 9 d
    let d5 := toeplitz5 v4_9 9 d
    let isTame := d == 3 || d == 7 || d == 8
    let exp5 : Int := if isTame then 0 else if (d + 4 + 1) % 2 == 0 then 1 else -1
    d4 == 1 && d5 == exp5

end SLkWildCore


