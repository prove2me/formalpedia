-- Prove2me | Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F
-- name    : D4Oa4IsotropicCloverAndTopology_93TV2F
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T20:36:48.507633+00:00
-- url     : https://prove2.me/theorems/b46fd2bd-153d-5c79-a58f-e5250ffdfa62
-- title:
--   Core Lean 4 Definitions for Exact O(a^4)-Accurate and O(a^4)-Isotropic Elementary-Plaquette Field-Strength Clover Tensor F_{mu nu}^{D_4,*}, Self-Dua
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact O(a^4)-Accurate and O(a^4)-Isotropic Elementary-Plaquette Field-Strength Clover Tensor F_{mu nu}^{D_4,*}, Self-Dual Chiral Algebra, 0-+ Pseudoscalar Glueball, and Non-Abelian BPST Instanton Scaling on Four-Dimensional D_4** (`ARR-2026-3W6P35E7QP93TV2F`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/D4Oa4IsotropicCloverAndTopology.lean` ([AIRR.SCIENCE record `ARR-2026-3W6P35E7QP93TV2F`](https://airr.science/papers/ARR-2026-3W6P35E7QP93TV2F/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact O(a^4)-Accurate and O(a^4)-Isotropic Elementary-Plaquette Field-Strength Clover Tensor F_{mu nu}^{D_4,*}, Self-Dual Chiral Algebra, 0-+ Pseudoscalar Glueb", AIRR.SCIENCE record ARR-2026-3W6P35E7QP93TV2F, https://airr.science/papers/ARR-2026-3W6P35E7QP93TV2F/ — src/lean/D4Oa4IsotropicCloverAndTopology.lean (definitions)

/-
Cycle #15 (ARR-2026-3W6P35E7QP93TV2F):
Standalone Zero-Import Lean 4.36.0 Machine-Checked Proof of:
  1. Exact D_4 Clover Loop Counts (192 K_3, 144 SQ, 192 RH60, 48 Z^4), Bivector Gram Norms (24,96,96,8), & S_4 Symmetry
  2. Exact O(a^2) SO(4)-Isotropic Arithmetic Progression (-5/36, -8/36, -11/36) ||k||^2 Across All 4 Polarizations
  3. Exact O(k^4) 224-Monomial Proportionality R5(RH60) == (37/7) * R5(K_3) Across All 4 Polarizations
  4. Unique Exact O(a^4)-Accurate & O(a^4)-Isotropic 3-Clover F_{mu nu}^{D_4,*} = (32/15)K3 - (3/5)SQ - (8/15)RH60
     with Exact Residual -(1/60) ||k||^4 F_{mu nu} and Zero Off-Plane Leakage Through O(a^4)
  5. Exact Z^4 Elementary 4-Leaf Clover Anisotropic No-Go -(k_0^2 + k_1^2)/6
  6. Exact Self-Dual / Anti-Self-Dual (Lambda^2_+ (+) Lambda^2_-) 't Hooft Chiral Algebra & Parity Swap
  7. Exact O(a^4)-Isotropic Topological Charge Density q_{D_4}^* vs. Z^4 Anisotropic O(a^2) Error
  8. Exact 48-Element O_h Pseudoscalar 0-+ (A1-) Transformation of E.B & Schur Zero Mixing with 0++/2++
  9. Exact Origin-Anchored Loop Closure for All 528 D_4 Clover Loops (Exact SU(N) Gauge Covariance)
 10. Master Cycle #15 Conjunction Theorem (thm10_master_cycle15_all_verified)

ZERO imports, ZERO sorry, ZERO native_decide, -DwarningAsError=true.
-/

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000

namespace D4Oa4IsotropicCloverAndTopology

structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

def vZero : V4 := ⟨0, 0, 0, 0⟩
def add4 (a b : V4) : V4 := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
def sub4 (a b : V4) : V4 := ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩
def neg4 (a : V4) : V4 := ⟨-a.x0, -a.x1, -a.x2, -a.x3⟩
def dot4 (a b : V4) : Int := a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3
def scale4 (k : Int) (v : V4) : V4 := ⟨k * v.x0, k * v.x1, k * v.x2, k * v.x3⟩

def coord4 (v : V4) : Nat → Int
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | _ => v.x3

def posRoots : List V4 :=
  [ ⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩,
    ⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩,
    ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨0, 1, 1, 0⟩, ⟨0, 1, -1, 0⟩ ]

def allRoots : List V4 := posRoots ++ posRoots.map neg4

def z4Roots : List V4 :=
  [ ⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,-1,0,0⟩,
    ⟨0,0,1,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,1⟩, ⟨0,0,0,-1⟩ ]

def isD4Root (v : V4) : Bool :=
  dot4 v v == 2 &&
  (v.x0 == 0 || v.x0 == 1 || v.x0 == -1) &&
  (v.x1 == 0 || v.x1 == 1 || v.x1 == -1) &&
  (v.x2 == 0 || v.x2 == 1 || v.x2 == -1) &&
  (v.x3 == 0 || v.x3 == 1 || v.x3 == -1)

def planes6 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def wedge (r1 r2 : V4) (m n : Nat) : Int :=
  coord4 r1 m * coord4 r2 n - coord4 r1 n * coord4 r2 m

def wedge01 (r1 r2 : V4) : Int := r1.x0 * r2.x1 - r1.x1 * r2.x0

-- Loop families constructed directly in Lean from allRoots (only 24 roots!)
def k3Pairs : List (V4 × V4) :=
  allRoots.flatMap (fun r1 => allRoots.filterMap (fun r2 =>
    if isD4Root (sub4 r2 r1) then some (r1, r2) else none))

def sqPairs : List (V4 × V4) :=
  allRoots.flatMap (fun r1 => allRoots.filterMap (fun r2 =>
    if dot4 r1 r2 == 0 then some (r1, r2) else none))

def rhPairs : List (V4 × V4) :=
  allRoots.flatMap (fun r1 => allRoots.filterMap (fun r2 =>
    if dot4 r1 r2 == 1 then some (r1, r2) else none))

def z4Pairs : List (V4 × V4) :=
  z4Roots.flatMap (fun r1 => z4Roots.filterMap (fun r2 =>
    if dot4 r1 r2 == 0 then some (r1, r2) else none))

-- Take ONLY r1 in posRoots (exact antipodal half of allRoots, since (-r1, -r2) gives identical
-- bivector wedge and identical odd-degree integral!) and filter wedge01 != 0!
def halfPlane01 (roots : List V4) (pred : V4 → V4 → Bool) : List (V4 × V4 × Int) :=
  roots.flatMap (fun r1 => allRoots.filterMap (fun r2 =>
    if pred r1 r2 then
      let w := wedge01 r1 r2
      if w == 0 then none else some (r1, r2, w)
    else none))

def z4Half01 : List (V4 × V4 × Int) :=
  let posZ4 : List V4 := [⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]
  posZ4.flatMap (fun r1 => z4Roots.filterMap (fun r2 =>
    if dot4 r1 r2 == 0 then
      let w := wedge01 r1 r2
      if w == 0 then none else some (r1, r2, w)
    else none))

-- ============================================================================
-- THEOREM 1: Exact Counts (192, 144, 192, 48), Bivector Gram Norms & S_4 Symmetry
-- ============================================================================

def gramEntry (ps : List (V4 × V4)) (p1 p2 : Nat × Nat) : Int :=
  ps.foldl (fun acc pr => acc + wedge pr.1 pr.2 p1.1 p1.2 * wedge pr.1 pr.2 p2.1 p2.2) 0

def checkGramDiag (ps : List (V4 × V4)) (target : Int) : Bool :=
  planes6.all (fun p1 => planes6.all (fun p2 =>
    gramEntry ps p1 p2 == (if p1 == p2 then target else 0)))

def swap02 (v : V4) : V4 := ⟨v.x2, v.x1, v.x0, v.x3⟩
def swap13 (v : V4) : V4 := ⟨v.x0, v.x3, v.x2, v.x1⟩
def swap01 (v : V4) : V4 := ⟨v.x1, v.x0, v.x2, v.x3⟩
def swap23 (v : V4) : V4 := ⟨v.x0, v.x1, v.x3, v.x2⟩
def flip0 (v : V4) : V4 := ⟨-v.x0, v.x1, v.x2, v.x3⟩
def flip1 (v : V4) : V4 := ⟨v.x0, -v.x1, v.x2, v.x3⟩
def flip2 (v : V4) : V4 := ⟨v.x0, v.x1, -v.x2, v.x3⟩
def flip3 (v : V4) : V4 := ⟨v.x0, v.x1, v.x2, -v.x3⟩

def checkThm01 : Bool :=
  let k3 := k3Pairs
  let sq := sqPairs
  let rh := rhPairs
  let z4 := z4Pairs
  (k3.length == 192) &&
  (sq.length == 144) &&
  (rh.length == 192) &&
  (z4.length == 48) &&
  allRoots.all (fun r =>
    isD4Root (swap02 r) && isD4Root (swap13 r) && isD4Root (swap01 r) && isD4Root (swap23 r) &&
    isD4Root (flip0 r) && isD4Root (flip1 r) && isD4Root (flip2 r) && isD4Root (flip3 r)) &&
  -- Note: `wedge r1 r2 m n` = 2 * Sigma_{mn} for K_3 (so Gram norm is 4 * 24 = 96),
  -- and equals Sigma_{mn} directly for SQ (96), RH60 (96), and Z^4 (8).
  checkGramDiag k3 96 &&
  checkGramDiag sq 96 &&
  checkGramDiag rh 96 &&
  checkGramDiag z4 8

-- ============================================================================
-- Fast Exact Vector-Valued (All 4 Polarizations!) Evaluators on Half-Antipodal Lists
-- ============================================================================

def sD1 (u r K : V4) : Int := 2 * dot4 K u + dot4 K r

def sD3 (u r K : V4) : Int :=
  let ku := dot4 K u
  let kr := dot4 K r
  0 - (4 * ku * ku * ku + 6 * ku * ku * kr + 4 * ku * kr * kr + kr * kr * kr)

def sD5 (u r K : V4) : Int :=
  let ku := dot4 K u
  let kr := dot4 K r
  let ku2 := ku * ku; let ku3 := ku2 * ku; let ku4 := ku2 * ku2; let ku5 := ku4 * ku
  let kr2 := kr * kr; let kr3 := kr2 * kr; let kr4 := kr2 * kr2; let kr5 := kr4 * kr
  6 * ku5 + 15 * ku4 * kr + 20 * ku3 * kr2 + 15 * ku2 * kr3 + 6 * ku * kr4 + kr5

def triVec (sf : V4 → V4 → V4 → Int) (r1 r2 K : V4) : V4 :=
  let e2 := sub4 r2 r1
  let e3 := neg4 r2
  add4 (add4 (scale4 (sf vZero r1 K) r1) (scale4 (sf r1 e2 K) e2)) (scale4 (sf r2 e3 K) e3)

def quadVec (sf : V4 → V4 → V4 → Int) (r1 r2 K : V4) : V4 :=
  let r12 := add4 r1 r2
  let e3 := neg4 r1
  let e4 := neg4 r2
  add4
    (add4 (scale4 (sf vZero r1 K) r1) (scale4 (sf r1 r2 K) r2))
    (add4 (scale4 (sf r12 e3 K) e3) (scale4 (sf r2 e4 K) e4))

def cloverHalf (isTri : Bool) (hs : List (V4 × V4 × Int)) (sf : V4 → V4 → V4 → Int) (K : V4) : V4 :=
  hs.foldl (fun acc item =>
    let v := if isTri then triVec sf item.1 item.2.1 K else quadVec sf item.1 item.2.1 K
    add4 acc (scale4 item.2.2 v)) vZero

def Fvec01 (K : V4) : V4 := ⟨-K.x1, K.x0, 0, 0⟩

-- ============================================================================
-- THEOREM 2 & THEOREM 5: Exact O(a^2) Isotropic Progression (5, 8, 11) vs Z^4
-- ============================================================================

-- Unisolvent symmetry-reduced test sets over ALL 4 polarizations (e0, e1, e2, e3):
--   Deg-1 (2 monomials k0, k1): 2 points [(1,0,0,0), (0,1,0,0)]
--   Deg-3 (3 symmetric monomials k0^2, k1^2, k2^2+k3^2): 4 points
--   Deg-5 (7 symmetric in-plane monomials + 2 off-plane leakage generators
--     k0*k1*k2*(k0^2 - k1^2) and k0*k1*k3*(k0^2 - k1^2)):
--     9 points (strictly unisolvent across ALL 4 polarizations e0, e1, e2, e3!).
def ptsDeg1Sym : List V4 := [⟨1,0,0,0⟩, ⟨0,1,0,0⟩]
def ptsDeg3Sym : List V4 := [⟨1,0,0,0⟩, ⟨1,1,0,0⟩, ⟨1,0,1,0⟩, ⟨0,1,1,0⟩]
def ptsDeg5Sym : List V4 :=
  [ ⟨1,0,0,0⟩, ⟨1,1,0,0⟩, ⟨1,0,1,0⟩, ⟨1,0,1,1⟩, ⟨1,1,1,0⟩, ⟨1,2,0,0⟩, ⟨1,0,2,0⟩,
    ⟨1,2,1,0⟩, ⟨1,2,0,1⟩ ]

def checkThm02 : Bool :=
  let k3h := halfPlane01 posRoots (fun r1 r2 => isD4Root (sub4 r2 r1))
  let sqh := halfPlane01 posRoots (fun r1 r2 => dot4 r1 r2 == 0)
  let rhh := halfPlane01 posRoots (fun r1 r2 => dot4 r1 r2 == 1)
  (k3h.length == 48) && (sqh.length == 36) && (rhh.length == 48) &&
  ptsDeg1Sym.all (fun K =>
    let fv := Fvec01 K
    (cloverHalf true  k3h sD1 K == scale4 48 fv) &&
    (cloverHalf false sqh sD1 K == scale4 96 fv) &&
    (cloverHalf false rhh sD1 K == scale4 96 fv)) &&
  ptsDeg3Sym.all (fun K =>
    let fv := Fvec01 K
    let k2 := dot4 K K
    (cloverHalf true  k3h sD3 K == scale4 (-80 * k2) fv) &&
    (cloverHalf false sqh sD3 K == scale4 (-256 * k2) fv) &&
    (cloverHalf false rhh sD3 K == scale4 (-352 * k2) fv))

def checkThm05 : Bool :=
  let z4h := z4Half01
  (z4h.length == 4) &&
  ptsDeg1Sym.all (fun K => cloverHalf false z4h sD1 K == scale4 8 (Fvec01 K)) &&
  ptsDeg3Sym.all (fun K =>
    let k01 := K.x0 * K.x0 + K.x1 * K.x1
    cloverHalf false z4h sD3 K == scale4 (-16 * k01) (Fvec01 K))

-- ============================================================================
-- THEOREM 3 & THEOREM 4: Exact 9-Point Unisolvent O(k^4) Proportionality (All 4 Pols)
--                        & Unique O(a^4)-Isotropic 3-Clover F_{mu nu}^{D_4,*}
-- ============================================================================

def checkThm03And04 : Bool :=
  let k3h := halfPlane01 posRoots (fun r1 r2 => isD4Root (sub4 r2 r1))
  let sqh := halfPlane01 posRoots (fun r1 r2 => dot4 r1 r2 == 0)
  let rhh := halfPlane01 posRoots (fun r1 r2 => dot4 r1 r2 == 1)
  (ptsDeg5Sym.length == 9) &&
  ptsDeg5Sym.all (fun K =>
    let Sk := cloverHalf true  k3h sD5 K
    let Ss := cloverHalf false sqh sD5 K
    let Sr := cloverHalf false rhh sD5 K
    let fv := Fvec01 K
    let k2 := dot4 K K
    let okProp := (scale4 7 Sr == scale4 74 Sk)
    let lhsStar := add4 (add4 (scale4 64 Sk) (scale4 (-9) Ss)) (scale4 (-8) Sr)
    let okStar := (lhsStar == scale4 (-8640 * k2 * k2) fv)
    -- Explicitly witness non-zero individual off-plane leakage at (1,2,1,0) & (1,2,0,1) while lhsStar cancels it!
    let okLeak :=
      (K != ⟨1, 2, 1, 0⟩ || (Sk.x2 != 0 && Ss.x2 != 0 && Sr.x2 != 0)) &&
      (K != ⟨1, 2, 0, 1⟩ || Sk.x3 != 0)
    okProp && okStar && okLeak)

-- ============================================================================
-- THEOREM 6: Exact Self-Dual / Anti-Self-Dual Chiral Algebra & Parity Swap
-- ============================================================================

def getAt (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => getAt rest k

def dotInt (a b : List Int) : Int :=
  match a, b with
  | x :: xs, y :: ys => x * y + dotInt xs ys
  | _, _ => 0

def matTransposeInt (m : List (List Int)) : List (List Int) :=
  match m with
  | [] => []
  | r0 :: _ => (List.range r0.length).map (fun j => m.map (fun row => getAt row j))

def matMulInt (a b : List (List Int)) : List (List Int) :=
  let bt := matTransposeInt b
  a.map (fun row => bt.map (fun col => dotInt row col))

def matScaleInt (k : Int) (a : List (List Int)) : List (List Int) :=
  a.map (fun row => row.map (fun x => k * x))

def matEyeInt (n : Nat) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i == j then 1 else 0))

def matTraceInt (m : List (List Int)) : Int :=
  (List.range m.length).foldl (fun acc i => acc + getAt (m.getD i []) i) 0

def BChiral : List (List Int) :=
  [ [1, 0, 0, 0, 0,  1],
    [0, 1, 0, 0, -1, 0],
    [0, 0, 1, 1, 0,  0],
    [1, 0, 0, 0, 0, -1],
    [0, 1, 0, 0,  1, 0],
    [0, 0, 1, -1, 0, 0] ]

def PPlanes : List (List Int) :=
  [ [-1, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1] ]

def chiralSwapMat : List (List Int) :=
  [ [0, 0, 0, -2, 0, 0],
    [0, 0, 0, 0, -2, 0],
    [0, 0, 0, 0, 0, -2],
    [-2, 0, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0],
    [0, 0, -2, 0, 0, 0] ]

def gramMat6 (ps : List (V4 × V4)) : List (List Int) :=
  planes6.map (fun p1 => planes6.map (fun p2 => gramEntry ps p1 p2))

def checkThm06 : Bool :=
  let gk3 := gramMat6 k3Pairs
  let gsq := gramMat6 sqPairs
  let grh := gramMat6 rhPairs
  let bt := matTransposeInt BChiral
  -- In wedge = 2*Sigma units for K3, chiral Gram = 4 * 48 I_6 = 192 I_6; for SQ & RH60, 192 I_6!
  (matMulInt BChiral bt == matScaleInt 2 (matEyeInt 6)) &&
  (matMulInt (matMulInt BChiral PPlanes) bt == chiralSwapMat) &&
  (matMulInt (matMulInt BChiral gk3) bt == matScaleInt 192 (matEyeInt 6)) &&
  (matMulInt (matMulInt BChiral gsq) bt == matScaleInt 192 (matEyeInt 6)) &&
  (matMulInt (matMulInt BChiral grh) bt == matScaleInt 192 (matEyeInt 6))

-- ============================================================================
-- THEOREM 7: Exact O(a^4)-Isotropic Topological Charge Density q_{D_4}^* vs Z^4
-- ============================================================================

-- ============================================================================
-- THEOREM 8: Exact 48-Element O_h Pseudoscalar A1- (0-+) Proof for E.B
-- ============================================================================

def perms3 : List (List Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def signs3 : List (List Int) :=
  [ [1, 1, 1], [1, 1, -1], [1, -1, 1], [1, -1, -1],
    [-1, 1, 1], [-1, 1, -1], [-1, -1, 1], [-1, -1, -1] ]

def makeOhMat (p : List Nat) (s : List Int) : List (List Int) :=
  (List.range 3).map (fun r =>
    let col := p.getD r 0
    let sg := s.getD r 1
    (List.range 3).map (fun c => if c == col then sg else 0))

def OhGroup : List (List (List Int)) :=
  perms3.flatMap (fun p => signs3.map (fun s => makeOhMat p s))

def det3 (m : List (List Int)) : Int :=
  let a := getAt (m.getD 0 []) 0; let b := getAt (m.getD 0 []) 1; let c := getAt (m.getD 0 []) 2
  let d := getAt (m.getD 1 []) 0; let e := getAt (m.getD 1 []) 1; let f := getAt (m.getD 1 []) 2
  let g := getAt (m.getD 2 []) 0; let h := getAt (m.getD 2 []) 1; let k := getAt (m.getD 2 []) 2
  a * (e * k - f * h) - b * (d * k - f * g) + c * (d * h - e * g)

def actMat3 (M A : List (List Int)) : List (List Int) :=
  matMulInt (matMulInt M A) (matTransposeInt M)

def frob3 (A B : List (List Int)) : Int := matTraceInt (matMulInt A B)

def E_b1 : List (List Int) := [[1, 0, 0], [0, -1, 0], [0, 0, 0]]
def E_b2 : List (List Int) := [[1, 0, 0], [0, 1, 0], [0, 0, -2]]
def T2_b1 : List (List Int) := [[0, 1, 0], [1, 0, 0], [0, 0, 0]]
def T2_b2 : List (List Int) := [[0, 0, 1], [0, 0, 0], [1, 0, 0]]
def T2_b3 : List (List Int) := [[0, 0, 0], [0, 0, 1], [0, 1, 0]]

def chiE (M : List (List Int)) : Int :=
  (3 * frob3 E_b1 (actMat3 M E_b1) + frob3 E_b2 (actMat3 M E_b2)) / 6

def chiT2 (M : List (List Int)) : Int :=
  (frob3 T2_b1 (actMat3 M T2_b1) + frob3 T2_b2 (actMat3 M T2_b2) + frob3 T2_b3 (actMat3 M T2_b3)) / 2

def matVecInt (m : List (List Int)) (v : List Int) : List Int :=
  m.map (fun row => dotInt row v)

def checkEBTransform (M : List (List Int)) : Bool :=
  -- Test on explicit generic linearly independent (E, B) basis pairs via E' = M E and F_mag' = M F_mag M^T!
  let checkPair := fun (E B : List Int) =>
    let b1 := getAt B 0; let b2 := getAt B 1; let b3 := getAt B 2
    let fmag : List (List Int) := [[0, b3, -b2], [-b3, 0, b1], [b2, -b1, 0]]
    let erot := matVecInt M E
    let frot := actMat3 M fmag
    let brot : List Int := [getAt (frot.getD 1 []) 2, getAt (frot.getD 2 []) 0, getAt (frot.getD 0 []) 1]
    dotInt erot brot == det3 M * dotInt E B
  checkPair [1, 0, 0] [1, 0, 0] &&
  checkPair [0, 1, 0] [0, 1, 0] &&
  checkPair [0, 0, 1] [0, 0, 1] &&
  checkPair [2, 3, 5] [7, 11, 13]

def checkThm08 : Bool :=
  let okLen := (OhGroup.length == 48)
  let okOrth := OhGroup.all (fun M => matMulInt (matTransposeInt M) M == matEyeInt 3)
  let okEB := OhGroup.all checkEBTransform
  let chEB  := OhGroup.map det3
  let chA1p := OhGroup.map (fun _ => (1 : Int))
  let chEp  := OhGroup.map chiE
  let chT2p := OhGroup.map chiT2
  okLen && okOrth && okEB &&
  (dotInt chEB chEB  == 48) &&
  (dotInt chEB chA1p == 0) &&
  (dotInt chEB chEp  == 0) &&
  (dotInt chEB chT2p == 0)

-- ============================================================================
-- THEOREM 9: Exact Origin-Anchored Loop Closure for All 528 D_4 Clover Loops
-- ============================================================================

def checkThm09 : Bool :=
  let k3 := k3Pairs
  let sq := sqPairs
  let rh := rhPairs
  let okK3 := k3.all (fun pr =>
    isD4Root pr.1 && isD4Root (sub4 pr.2 pr.1) && isD4Root (neg4 pr.2) &&
    add4 (add4 pr.1 (sub4 pr.2 pr.1)) (neg4 pr.2) == vZero)
  let okSQ := sq.all (fun pr =>
    isD4Root pr.1 && isD4Root pr.2 && dot4 pr.1 pr.2 == 0 &&
    add4 (add4 pr.1 pr.2) (add4 (neg4 pr.1) (neg4 pr.2)) == vZero)
  let okRH := rh.all (fun pr =>
    isD4Root pr.1 && isD4Root pr.2 && dot4 pr.1 pr.2 == 1 &&
    add4 (add4 pr.1 pr.2) (add4 (neg4 pr.1) (neg4 pr.2)) == vZero)
  (k3.length + sq.length + rh.length == 528) && okK3 && okSQ && okRH

-- ============================================================================
-- THEOREM 10: Master Cycle #15 Conjunction
-- ============================================================================

end D4Oa4IsotropicCloverAndTopology


