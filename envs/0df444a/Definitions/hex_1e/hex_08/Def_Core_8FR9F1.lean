-- Prove2me | Definitions.hex_1e.hex_08.Def_Core_8FR9F1
-- name    : Core_8FR9F1
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T15:17:27.355359+00:00
-- url     : https://prove2.me/theorems/1e085008-0126-5c7a-b923-dd096c0bfb06
-- title:
--   Core Lean 4 Definitions for Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N)
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^4 and D_4** (`ARR-2026-3SGM2WTF428FR9F1`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/Core.lean` ([AIRR.SCIENCE record `ARR-2026-3SGM2WTF428FR9F1`](https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean (definitions)

/-!
YM-247: Permanent Quark Confinement at Arbitrarily Large Fundamental Coupling
in Four-Dimensional SU(N) Anti-Adjoint Lattice Gauge Theory on Z^4 and D_4.

Standalone Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero Classical.choice)
formal verification of the core algebraic, combinatorial, and geometric theorems.
-/

namespace YM247

set_option maxRecDepth 200000

/-! ### Part 1: 4D D_4 Root System, Symplectic Ground State, Projected Area & Degree -/

abbrev Vec4 := Int × Int × Int × Int

def dot4 (u v : Vec4) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- The 24 minimal roots of the 4D D_4 lattice: permutations of (+-1, +-1, 0, 0). -/
def d4Roots : List Vec4 :=
  [ ( 1,  1,  0,  0), ( 1, -1,  0,  0), (-1,  1,  0,  0), (-1, -1,  0,  0),
    ( 1,  0,  1,  0), ( 1,  0, -1,  0), (-1,  0,  1,  0), (-1,  0, -1,  0),
    ( 1,  0,  0,  1), ( 1,  0,  0, -1), (-1,  0,  0,  1), (-1,  0,  0, -1),
    ( 0,  1,  1,  0), ( 0,  1, -1,  0), ( 0, -1,  1,  0), ( 0, -1, -1,  0),
    ( 0,  1,  0,  1), ( 0,  1,  0, -1), ( 0, -1,  0,  1), ( 0, -1,  0, -1),
    ( 0,  0,  1,  1), ( 0,  0,  1, -1), ( 0,  0, -1,  1), ( 0,  0, -1, -1) ]

/-- Structural recursive helpers (zero Classical.choice). -/
def intEq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

def myLength {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => myLength xs + 1

def myAppend {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: myAppend xs ys

def myFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: myFilter p xs else myFilter p xs

def myMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs

def myAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then myAll p xs else false

def myAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => if p x then true else myAny p xs

/-- Ordered pairs (r1, r2) with idx(r1) < idx(r2) and r1 . r2 = 1 (elementary origin triangles). -/
def pairsWithDotOneAux : List Vec4 → List (Vec4 × Vec4)
  | [] => []
  | r :: rs =>
      myAppend (myMap (fun s => (r, s)) (myFilter (fun s => intEq (dot4 r s) 1) rs)) (pairsWithDotOneAux rs)

def d4OriginTriangles : List (Vec4 × Vec4) :=
  pairsWithDotOneAux d4Roots

/-- Standard symplectic skew-symmetric bilinear form B = e_0 ^ e_1 + e_2 ^ e_3. -/
def sympB (u v : Vec4) : Int :=
  (u.1 * v.2.1 - u.2.1 * v.1) + (u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1)

/-- General skew-symmetric 4x4 form parameterized by (b01, b02, b03, b12, b13, b23). -/
def skewEval (b01 b02 b03 b12 b13 b23 : Int) (u v : Vec4) : Int :=
  b01 * (u.1 * v.2.1 - u.2.1 * v.1) +
  b02 * (u.1 * v.2.2.1 - u.2.2.1 * v.1) +
  b03 * (u.1 * v.2.2.2 - u.2.2.2 * v.1) +
  b12 * (u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1) +
  b13 * (u.2.1 * v.2.2.2 - u.2.2.2 * v.2.1) +
  b23 * (u.2.2.1 * v.2.2.2 - u.2.2.2 * v.2.2.1)

/-- Twice the Euclidean area of the projection of triangle (0, r1, r2) onto the (x0, x1)-plane. -/
def twoProjArea01 (p : Vec4 × Vec4) : Nat :=
  (p.1.1 * p.2.2.1 - p.1.2.1 * p.2.1).natAbs

/-- Check whether a skew form has unit flux (+-1) on all 96 D_4 triangles. -/
def isUnitFluxForm (b01 b02 b03 b12 b13 b23 : Int) : Bool :=
  myAll (fun p =>
    let f := skewEval b01 b02 b03 b12 b13 b23 p.1 p.2
    intEq (f * f) 1) d4OriginTriangles

/-- Count over {-1, 0, 1} for one coordinate. -/
def countVals (f : Int → Nat) : Nat :=
  f (-1) + f 0 + f 1

/-- Count of skew-symmetric forms in {-1, 0, 1}^6 having unit flux (+-1) on all 96 D_4 triangles. -/
def unitFluxFormCount : Nat :=
  countVals fun b01 =>
  countVals fun b02 =>
  countVals fun b03 =>
  countVals fun b12 =>
  countVals fun b13 =>
  countVals fun b23 =>
    if isUnitFluxForm b01 b02 b03 b12 b13 b23 then 1 else 0

/-! ### Part 2: Exact Sphere-Dimension Sum & Haar Ball Induction -/

/-- Sum of sphere dimensions sum_{j=2}^N (2j - 1). -/
def sumOddFrom3 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => sumOddFrom3 (n + 1) + (2 * (n + 2) - 1)

/-! ### Part 3: Core Analytic Inequalities in Exact Integer Arithmetic -/

/-! ### Part 4: Torus Minimal Area & D_4 Orbit Parity -/

/-! ### Part 5: Z^4 2-Periodic Alternating Flux, D_4 Quarter-Square Containment, & Minimal Areas -/

/-- Exact 2-periodic alternating gauge potential A_mu(x) = sum_{nu < mu} (x_nu mod 2) on Z^4. -/
def z4AltPot (mu : Nat) (x : Vec4) : Int :=
  match mu with
  | 0 => 0
  | 1 => x.1 % 2
  | 2 => x.1 % 2 + x.2.1 % 2
  | _ => x.1 % 2 + x.2.1 % 2 + x.2.2.1 % 2

/-- Unit basis shift in coordinate mu on Z^4. -/
def z4Shift (mu : Nat) (x : Vec4) : Vec4 :=
  match mu with
  | 0 => (x.1 + 1, x.2.1, x.2.2.1, x.2.2.2)
  | 1 => (x.1, x.2.1 + 1, x.2.2.1, x.2.2.2)
  | 2 => (x.1, x.2.1, x.2.2.1 + 1, x.2.2.2)
  | _ => (x.1, x.2.1, x.2.2.1, x.2.2.2 + 1)

/-- Plaquette circulation F_{nu, mu}(x) = A_mu(x + e_nu) - A_mu(x) - (A_nu(x + e_mu) - A_nu(x)). -/
def z4PlaqFlux (nu mu : Nat) (x : Vec4) : Int :=
  (z4AltPot mu (z4Shift nu x) - z4AltPot mu x) - (z4AltPot nu (z4Shift mu x) - z4AltPot nu x)

/-- Structural integer comparison <= (zero Classical.choice). -/
def intLe (a b : Int) : Bool :=
  match Int.sub b a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intMin (a b : Int) : Int := if intLe a b then a else b
def intMax (a b : Int) : Int := if intLe a b then b else a

/-! ### Part 6: Site-Reflection Orbit Grids on Z^4 (K=24, L in 4N) and D_4 (K=32, Omitted-Vertex Invariance) -/

/-- Exhaustive check that for every unit 3-cube base parity (a0, a1, a2) in {0,1}^3,
    constant-coordinate parity p0 in {0,1}, and valid D_4 omitted-vertex parity triple
    (c0, c1, c2) in {0,1}^3 with (c0 + c1 + c2) % 2 = p0, there is a UNIQUE corner offset
    (e0, e1, e2) in {0,1}^3 with (a_i + e_i) % 2 = c_i. -/
def bits : List Nat := [0, 1]

def countBit (f : Nat → Nat) : Nat := f 0 + f 1

def uniqueCornerInCube (a0 a1 a2 c0 c1 c2 : Nat) : Bool :=
  let cnt :=
    countBit fun e0 =>
    countBit fun e1 =>
    countBit fun e2 =>
      if Nat.beq ((a0 + e0) % 2) c0 && Nat.beq ((a1 + e1) % 2) c1 && Nat.beq ((a2 + e2) % 2) c2
      then 1 else 0
  Nat.beq cnt 1

def checkAllD4CubeCorners : Bool :=
  myAll (fun a0 =>
  myAll (fun a1 =>
  myAll (fun a2 =>
  myAll (fun p0 =>
  myAll (fun c0 =>
  myAll (fun c1 =>
  myAll (fun c2 =>
    if Nat.beq ((c0 + c1 + c2) % 2) p0 then uniqueCornerInCube a0 a1 a2 c0 c1 c2 else true)
    bits) bits) bits) bits) bits) bits) bits

end YM247


