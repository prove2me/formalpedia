-- Prove2me | Definitions.hex_e6.hex_6a.Def_Core_9DATBP
-- name    : Core_9DATBP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T08:37:39.60828+00:00
-- url     : https://prove2.me/theorems/e66a6689-288f-5f48-9d62-c53d8e9c68cb
-- title:
--   Core Lean 4 Definitions for Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition B
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Lattice Gauge Theory on D4 and Z4** (`ARR-2026-3CCKMJ43D99DATBP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/Core.lean` ([AIRR.SCIENCE record `ARR-2026-3CCKMJ43D99DATBP`](https://airr.science/papers/ARR-2026-3CCKMJ43D99DATBP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Latti", AIRR.SCIENCE record ARR-2026-3CCKMJ43D99DATBP, https://airr.science/papers/ARR-2026-3CCKMJ43D99DATBP/ — src/lean/Core.lean (definitions)

/-
  YM-246 Formal Verification Core (Lean 4.36.0, Init-only, zero sorryAx, zero Classical.choice)
  Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy,
  and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Theory on D4 and Z4.
-/

namespace YM246

/-! ## Pure structural helpers (zero Classical.choice) -/

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then allL p xs else false

def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => if p x then true else anyL p xs

def countL {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countL p xs

def filterL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filterL p xs else filterL p xs

def intEq (a b : Int) : Bool := decide (a = b)
def intLt (a b : Int) : Bool := decide (a < b)
def intLe (a b : Int) : Bool := decide (a ≤ b)

structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
deriving Repr

def vec4Eq (u v : Vec4) : Bool :=
  intEq u.x0 v.x0 && intEq u.x1 v.x1 && intEq u.x2 v.x2 && intEq u.x3 v.x3

def vec4Add (u v : Vec4) : Vec4 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩

def vec4Dot (u v : Vec4) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

def vec4Sum (u : Vec4) : Int :=
  u.x0 + u.x1 + u.x2 + u.x3

def vec4Weight (u : Vec4) : Int :=
  1000 * u.x0 + 100 * u.x1 + 10 * u.x2 + u.x3

def memVec4 (v : Vec4) (xs : List Vec4) : Bool :=
  anyL (vec4Eq v) xs

/-! ## Explicit 24-root system of 4D D4 -/

def d4Roots : List Vec4 :=
  [ ⟨ 1, 1, 0, 0⟩, ⟨ 1,-1, 0, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨-1,-1, 0, 0⟩,
    ⟨ 1, 0, 1, 0⟩, ⟨ 1, 0,-1, 0⟩, ⟨-1, 0, 1, 0⟩, ⟨-1, 0,-1, 0⟩,
    ⟨ 1, 0, 0, 1⟩, ⟨ 1, 0, 0,-1⟩, ⟨-1, 0, 0, 1⟩, ⟨-1, 0, 0,-1⟩,
    ⟨ 0, 1, 1, 0⟩, ⟨ 0, 1,-1, 0⟩, ⟨ 0,-1, 1, 0⟩, ⟨ 0,-1,-1, 0⟩,
    ⟨ 0, 1, 0, 1⟩, ⟨ 0, 1, 0,-1⟩, ⟨ 0,-1, 0, 1⟩, ⟨ 0,-1, 0,-1⟩,
    ⟨ 0, 0, 1, 1⟩, ⟨ 0, 0, 1,-1⟩, ⟨ 0, 0,-1, 1⟩, ⟨ 0, 0,-1,-1⟩ ]

def d4PosRoots : List Vec4 :=
  filterL (fun r => intLt 0 (vec4Weight r)) d4Roots

def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.map (fun y => (x, y))) ++ pairsOf xs

def originTriangles : List (Vec4 × Vec4) :=
  filterL (fun p => intEq (vec4Dot p.1 p.2) 1) (pairsOf d4Roots)

def triCrossesSiteH0 (p : Vec4 × Vec4) : Bool :=
  let a := p.1.x0
  let b := p.2.x0
  (intLt a 0 || intLt b 0) && (intLt 0 a || intLt 0 b)

def triCrossesDiag01 (p : Vec4 × Vec4) : Bool :=
  let a := p.1.x0 - p.1.x1
  let b := p.2.x0 - p.2.x1
  (intLt a 0 || intLt b 0) && (intLt 0 a || intLt 0 b)

def isPeelablePosRoot (d : Vec4) : Bool :=
  anyL (fun r1 => memVec4 (vec4Add r1 d) d4PosRoots) d4PosRoots

/-! ## Theorem 1: D4 Zero-Crossing Site-RP, Parity Obstruction & 11-of-12 Peelability -/

/-! ## Theorem 2: Exact SU(2) Cartan & Root Rectification Algebra (Universal sqrt(2) Gain) -/

/-! ## Theorem 3: Exact SU(3) Antipodal Cartan Identity & Cubic Minimal Polynomial Uniqueness -/

/-! ## Theorem 4: Universal All-(N >= 4) Traceless Two-Minus-One Polygon Construction in SU(N) -/

/-- Exact representation of unit-circle eigenvalues in Q(sqrt(3), i) scaled by 2:
    each pair `(re2, im2, isSqrt3)` represents either `(re2/2) + i(im2/2)` or `(re2/2) + i(im2*sqrt(3)/2)`.
    Specifically we use the 6 unit complex numbers:
      m1   = -1              (angle pi)
      p1   = +1              (angle 0)
      pi_  = +i              (angle +pi/2)
      mi_  = -i              (angle -pi/2)
      w6p  = (1 + i sqrt3)/2 (angle +pi/3)
      w6m  = (1 - i sqrt3)/2 (angle -pi/3)
    Represent angles in units of pi/6 (mod 12):
      m1 -> 6, p1 -> 0, pi_ -> 3, mi_ -> 9, w6p -> 2, w6m -> 10.
    Every element has exact modulus 1! -/
inductive UnitPhase6 where
  | m1   -- -1,               2*Re = -2, 2*Im_1 =  0, 2*Im_s3 =  0, angle = 6*(pi/6)
  | p1   -- +1,               2*Re = +2, 2*Im_1 =  0, 2*Im_s3 =  0, angle = 0*(pi/6)
  | pi_  -- +i,               2*Re =  0, 2*Im_1 = +2, 2*Im_s3 =  0, angle = 3*(pi/6)
  | mi_  -- -i,               2*Re =  0, 2*Im_1 = -2, 2*Im_s3 =  0, angle = 9*(pi/6)
  | w6p  -- (1 + i*sqrt3)/2,  2*Re = +1, 2*Im_1 =  0, 2*Im_s3 = +1, angle = 2*(pi/6)
  | w6m  -- (1 - i*sqrt3)/2,  2*Re = +1, 2*Im_1 =  0, 2*Im_s3 = -1, angle = 10*(pi/6)

def re2 : UnitPhase6 → Int
  | .m1  => -2
  | .p1  =>  2
  | .pi_ =>  0
  | .mi_ =>  0
  | .w6p =>  1
  | .w6m =>  1

def im2One : UnitPhase6 → Int
  | .pi_ =>  2
  | .mi_ => -2
  | _    =>  0

def im2Sqrt3 : UnitPhase6 → Int
  | .w6p =>  1
  | .w6m => -1
  | _    =>  0

/-- Angle in units of pi/6: det = exp(i * (angleSum * pi/6)) = 1 iff angleSum % 12 = 0. -/
def angle6 : UnitPhase6 → Nat
  | .m1  => 6
  | .p1  => 0
  | .pi_ => 3
  | .mi_ => 9
  | .w6p => 2
  | .w6m => 10

def sumRe2 : List UnitPhase6 → Int
  | [] => 0
  | x :: xs => re2 x + sumRe2 xs

def sumIm2One : List UnitPhase6 → Int
  | [] => 0
  | x :: xs => im2One x + sumIm2One xs

def sumIm2Sqrt3 : List UnitPhase6 → Int
  | [] => 0
  | x :: xs => im2Sqrt3 x + sumIm2Sqrt3 xs

def sumAngle6 : List UnitPhase6 → Nat
  | [] => 0
  | x :: xs => angle6 x + sumAngle6 xs

def countM1 : List UnitPhase6 → Nat
  | [] => 0
  | .m1 :: xs => 1 + countM1 xs
  | _ :: xs => countM1 xs

def iPairs : Nat → List UnitPhase6
  | 0 => []
  | k + 1 => .pi_ :: .mi_ :: iPairs k

/-- Explicit traceless SU(N) matrix with at least two (-1) eigenvalues for EVERY N >= 4. -/
def tracelessTwoM1 (N : Nat) : List UnitPhase6 :=
  if N % 2 = 0 then
    .m1 :: .m1 :: .p1 :: .p1 :: iPairs ((N - 4) / 2)
  else
    .m1 :: .m1 :: .w6p :: .w6m :: .p1 :: iPairs ((N - 5) / 2)

/-! ## Theorem 5: Exact K4 Strictly-Balanced Spanning-Tree & Theta-Graph Norm Identities -/

/-- Exact K4 edge-disjoint decomposition into two 3-edge spanning trees T1 and T2,
    and strict balancedness 2 * rank(S) > |S| for all 62 nonempty proper subsets S of E(K4). -/
def k4Edges : List (Nat × Nat) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def bitOn (mask idx : Nat) : Bool := ((mask >>> idx) &&& 1) == 1

def subsetEdges (mask : Nat) : List (Nat × Nat) :=
  let rec go (idx : Nat) : List (Nat × Nat) → List (Nat × Nat)
    | [] => []
    | e :: es => if bitOn mask idx then e :: go (idx + 1) es else go (idx + 1) es
  go 0 k4Edges

def reachStep (es : List (Nat × Nat)) (v : Nat) : List Nat :=
  let rec go : List (Nat × Nat) → List Nat
    | [] => [v]
    | (a, b) :: rest =>
      if a == v then b :: go rest
      else if b == v then a :: go rest
      else go rest
  go es

def minNat (a b : Nat) : Nat := if a ≤ b then a else b

def compId (es : List (Nat × Nat)) (v : Nat) : Nat :=
  -- 3 relaxation steps suffice on 4 vertices to find minimum vertex in connected component
  let step (c : Nat → Nat) (u : Nat) : Nat :=
    (reachStep es u).foldl (fun acc w => minNat acc (c w)) (c u)
  let c0 : Nat → Nat := id
  let c1 := step c0
  let c2 := step c1
  let c3 := step c2
  c3 v

def numComps4 (es : List (Nat × Nat)) : Nat :=
  countL (fun v => compId es v == v) [0, 1, 2, 3]

def graphRank4 (es : List (Nat × Nat)) : Nat :=
  4 - numComps4 es

def allProperBalanced : Bool :=
  let rec go (m : Nat) : Bool :=
    match m with
    | 0 => true
    | k + 1 =>
      let es := subsetEdges (k + 1)
      let ok := (k + 1 == 63) || (es.length < 2 * graphRank4 es)
      if ok then go k else false
  go 62

end YM246


