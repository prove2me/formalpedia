-- Prove2me | Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM
-- name    : BlochQuantumDistanceLaplacianCore_8BTSYM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T09:02:32.720715+00:00
-- url     : https://prove2.me/theorems/08313be6-4a1f-5f84-9c78-d883290aa236
-- title:
--   Core Lean 4 Definitions for Universal Metric Frobenius Ceiling, Breakdown of the Kumar-Patra Normalized Distance Laplacian Gap Bound, and Bloch-Sphe
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Metric Frobenius Ceiling, Breakdown of the Kumar-Patra Normalized Distance Laplacian Gap Bound, and Bloch-Sphere Equiangular Dichotomy Across R, C, and H** (`ARR-2026-4S6ZFJ4KAE8BTSYM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BlochQuantumDistanceLaplacianCore.lean` ([AIRR.SCIENCE record `ARR-2026-4S6ZFJ4KAE8BTSYM`](https://airr.science/papers/ARR-2026-4S6ZFJ4KAE8BTSYM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Metric Frobenius Ceiling, Breakdown of the Kumar-Patra Normalized Distance Laplacian Gap Bound, and Bloch-Sphere Equiangular Dichotomy Across R, C, an", AIRR.SCIENCE record ARR-2026-4S6ZFJ4KAE8BTSYM, https://airr.science/papers/ARR-2026-4S6ZFJ4KAE8BTSYM/ â€” src/lean/BlochQuantumDistanceLaplacianCore.lean (definitions)

/-
  BlochQuantumDistanceLaplacianCore.lean
  Frontier F66 (ARR-2026-4S6ZFJ4KAE8BTSYM) — Standalone Constructive Lean 4.36.0 Core.
  Zero Mathlib dependencies; compiles under `lean -DwarningAsError=true`;
  strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.

  Scope:
  - Theorems 1–2 formalize the extracted scalar identities underlying Theorems 1.1–1.2:
      * Thm 1: K_n Frobenius/Cauchy-Schwarz scaling, exact half-gap identity on K_{2k, 2k}
               (`partial_2 = 1/3 + 2/(3*t_max)`), exact quarter-gap identity on T(3a, 3) = K_{a,a,a}
               (`partial_2 = 1/4 + 1/(2*t_max) < 2/3` for all `a >= 2`).
      * Thm 2: Bloch-sphere ETF(2, n) positivity `(n-1)*(n-2) > 0`, `(n-2)+2 = n`,
               and Gerzon-Bloch dimension thresholds `n <= d + 2` across R (3), C (4), H (6).
  - Theorems 3–6 formalize explicit finite matrix certificates by definitional `rfl` (`[propext]` only):
      * Thm 3: Exact zero-denominator `Z[sqrt(6)]` quaternion certificate for `M_5 = 18 * H_5` on `K_5`:
               Hermitian, zero diagonal, uniform off-diagonal norm squared `324`, and exact quadratic
               identity `3 * M_5^2 = 18*sqrt(6) * M_5 + 3888 * I_5` (certifying `3*H_5^2 = sqrt(6)*H_5 + 12*I_5`,
               eigenvalues `sqrt(6)` (mult 2) and `-2*sqrt(6)/3` (mult 3), attaining `partial_2^H(K_5) = 1 - sqrt(6)/4`).
      * Thm 4: Exact `Z[i]` conference matrix `S_4` on `K_4` (`S_4^2 = 3*I_4`, attaining `partial_2^C(K_4) = 1 - 1/sqrt(3)`)
               and real Paley `K_5` signing `P_5` (`P_5^3 = 5*P_5`, `Tr(P_5^2) = 20`, attaining `partial_2^R(K_5) = 1 - sqrt(5)/4`).
      * Thm 5: Explicit signed distance-matrix eigenvector certificates on `K_{4,4}` (half-gap `2/5 = 1/2 * 4/5`)
               and `K_{2,2,2}` (`1/3 = 1/4 + 1/12`).
      * Thm 6: Exact `rfl` positive-eigenspace certificates for the Bloch simplex Gram matrices `n*I_n - J_n`
               at `n = 4, 5, 7`, obstructing `R` (`d+1=2`), `C` (`d+1=3`), and `H` (`d+1=5`).
  - Theorem 7 gives zero-axiom `decide` proofs of the strict separation inequalities across K_4, K_5, K_6 and Kumar-Patra.
-/

namespace BlochQuantumDL

def intEq (x y : Int) : Bool :=
  match x - y with
  | Int.ofNat 0 => true
  | _ => false

def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => nthD xs n d

def listEq {α : Type} (eqA : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqA x y && listEq eqA xs ys
  | _, _ => false

-- ============================================================================
-- Exact Z[sqrt(6)] Quaternion Arithmetic & M_5 = 18 * H_5 Certificate on K_5
-- ============================================================================

structure ZS6 where
  a : Int  -- rational part
  b : Int  -- coefficient of sqrt(6)

def ZS6.zero : ZS6 := ⟨0, 0⟩
def ZS6.add (u v : ZS6) : ZS6 := ⟨u.a + v.a, u.b + v.b⟩
def ZS6.neg (u : ZS6) : ZS6 := ⟨-u.a, -u.b⟩
def ZS6.mul (u v : ZS6) : ZS6 := ⟨u.a * v.a + 6 * u.b * v.b, u.a * v.b + u.b * v.a⟩
def ZS6.scale (s : Int) (u : ZS6) : ZS6 := ⟨s * u.a, s * u.b⟩
def ZS6.eq (u v : ZS6) : Bool := intEq u.a v.a && intEq u.b v.b

structure ZQ6 where
  w : ZS6
  x : ZS6
  y : ZS6
  z : ZS6

def ZQ6.zero : ZQ6 := ⟨ZS6.zero, ZS6.zero, ZS6.zero, ZS6.zero⟩
def ZQ6.add (p q : ZQ6) : ZQ6 :=
  ⟨ZS6.add p.w q.w, ZS6.add p.x q.x, ZS6.add p.y q.y, ZS6.add p.z q.z⟩
def ZQ6.conj (p : ZQ6) : ZQ6 :=
  ⟨p.w, ZS6.neg p.x, ZS6.neg p.y, ZS6.neg p.z⟩
def ZQ6.mul (p q : ZQ6) : ZQ6 :=
  let sub := fun u v => ZS6.add u (ZS6.neg v)
  ⟨sub (sub (sub (ZS6.mul p.w q.w) (ZS6.mul p.x q.x)) (ZS6.mul p.y q.y)) (ZS6.mul p.z q.z),
   sub (ZS6.add (ZS6.add (ZS6.mul p.w q.x) (ZS6.mul p.x q.w)) (ZS6.mul p.y q.z)) (ZS6.mul p.z q.y),
   ZS6.add (ZS6.add (sub (ZS6.mul p.w q.y) (ZS6.mul p.x q.z)) (ZS6.mul p.y q.w)) (ZS6.mul p.z q.x),
   ZS6.add (sub (ZS6.add (ZS6.mul p.w q.z) (ZS6.mul p.x q.y)) (ZS6.mul p.y q.x)) (ZS6.mul p.z q.w)⟩
def ZQ6.normSq (p : ZQ6) : ZS6 :=
  ZS6.add (ZS6.add (ZS6.mul p.w p.w) (ZS6.mul p.x p.x)) (ZS6.add (ZS6.mul p.y p.y) (ZS6.mul p.z p.z))
def ZQ6.eq (p q : ZQ6) : Bool :=
  ZS6.eq p.w q.w && ZS6.eq p.x q.x && ZS6.eq p.y q.y && ZS6.eq p.z q.z
def ZQ6.scaleZS6 (s : ZS6) (p : ZQ6) : ZQ6 :=
  ⟨ZS6.mul s p.w, ZS6.mul s p.x, ZS6.mul s p.y, ZS6.mul s p.z⟩

def mk18 : ZQ6 := ⟨⟨18, 0⟩, ZS6.zero, ZS6.zero, ZS6.zero⟩
def mkS6 (w x y z : Int) : ZQ6 := ⟨⟨0, w⟩, ⟨0, x⟩, ⟨0, y⟩, ⟨0, z⟩⟩

-- M_5 = 18 * H_5 in (Z[sqrt(6)] otimes H)^{5 x 5}:
def M5 : List (List ZQ6) := [
  [ZQ6.zero, mk18,            mk18,            mk18,            mk18],
  [mk18,     ZQ6.zero,        mkS6 2 0 (-5) 5, mkS6 2 5 0 (-5), mkS6 2 (-5) 5 0],
  [mk18,     mkS6 2 0 5 (-5), ZQ6.zero,        mkS6 2 (-5) (-5) 0, mkS6 2 5 0 5],
  [mk18,     mkS6 2 (-5) 0 5, mkS6 2 5 5 0,    ZQ6.zero,        mkS6 2 0 (-5) (-5)],
  [mk18,     mkS6 2 5 (-5) 0, mkS6 2 (-5) 0 (-5), mkS6 2 0 5 5, ZQ6.zero]
]

def matMulQ6 (n : Nat) (A B : List (List ZQ6)) : List (List ZQ6) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl
        (fun s r => ZQ6.add s (ZQ6.mul (nthD (nthD A i []) r ZQ6.zero) (nthD (nthD B r []) j ZQ6.zero)))
        ZQ6.zero

def checkM5QuaternionETF : Bool :=
  let structOk := (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      let eij := nthD (nthD M5 i []) j ZQ6.zero
      let eji := nthD (nthD M5 j []) i ZQ6.zero
      let herm := ZQ6.eq eij (ZQ6.conj eji)
      let normOk := if i == j then ZQ6.eq eij ZQ6.zero else ZS6.eq (ZQ6.normSq eij) ⟨324, 0⟩
      herm && normOk
  let M5_2 := matMulQ6 5 M5 M5
  -- Verify 3 * M5^2 = 18*sqrt(6) * M5 + 3888 * I_5 (i.e. 3 * H5^2 = sqrt(6) * H5 + 12 * I_5)!
  let quadOk := (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      let lhs := ZQ6.scaleZS6 ⟨3, 0⟩ (nthD (nthD M5_2 i []) j ZQ6.zero)
      let t1 := ZQ6.scaleZS6 ⟨0, 18⟩ (nthD (nthD M5 i []) j ZQ6.zero)
      let rhs := if i == j then ZQ6.add t1 ⟨⟨3888, 0⟩, ZS6.zero, ZS6.zero, ZS6.zero⟩ else t1
      ZQ6.eq lhs rhs
  structOk && quadOk

-- ============================================================================
-- Exact Z[i] Conference Matrix S_4 (K_4) & Real Paley Matrix P_5 (K_5)
-- ============================================================================

structure ZG where
  re : Int
  im : Int

def ZG.zero : ZG := ⟨0, 0⟩
def ZG.one  : ZG := ⟨1, 0⟩
def ZG.ii   : ZG := ⟨0, 1⟩
def ZG.mii  : ZG := ⟨0, -1⟩
def ZG.add (a b : ZG) : ZG := ⟨a.re + b.re, a.im + b.im⟩
def ZG.mul (a b : ZG) : ZG := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def ZG.conj (a : ZG) : ZG := ⟨a.re, -a.im⟩
def ZG.normSq (a : ZG) : Int := a.re * a.re + a.im * a.im
def ZG.eq (a b : ZG) : Bool := intEq a.re b.re && intEq a.im b.im

def matMulG (n : Nat) (A B : List (List ZG)) : List (List ZG) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl
        (fun s r => ZG.add s (ZG.mul (nthD (nthD A i []) r ZG.zero) (nthD (nthD B r []) j ZG.zero)))
        ZG.zero

def S4 : List (List ZG) := [
  [ZG.zero, ZG.one, ZG.one, ZG.one],
  [ZG.one,  ZG.zero, ZG.ii, ZG.mii],
  [ZG.one,  ZG.mii, ZG.zero, ZG.ii],
  [ZG.one,  ZG.ii,  ZG.mii, ZG.zero]
]

def matMulI (n : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl (fun s r => s + nthD (nthD A i []) r 0 * nthD (nthD B r []) j 0) 0

def matVecI (M : List (List Int)) (v : List Int) : List Int :=
  M.map fun row =>
    (List.range v.length).foldl (fun s j => s + nthD row j 0 * nthD v j 0) 0

-- Real Paley K_5 signing (+1 on C_5, -1 on complement C_5): P_5^3 = 5*P_5, Tr(P_5^2) = 20!
def P5 : List (List Int) := [
  [ 0,  1, -1, -1,  1],
  [ 1,  0,  1, -1, -1],
  [-1,  1,  0,  1, -1],
  [-1, -1,  1,  0,  1],
  [ 1, -1, -1,  1,  0]
]

def checkS4AndP5 : Bool :=
  let okS4Struct := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let eij := nthD (nthD S4 i []) j ZG.zero
      let eji := nthD (nthD S4 j []) i ZG.zero
      ZG.eq eij (ZG.conj eji) && (if i == j then ZG.eq eij ZG.zero else intEq (ZG.normSq eij) 1)
  let S4_2 := matMulG 4 S4 S4
  let okS4Sq := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let e := nthD (nthD S4_2 i []) j ZG.zero
      if i == j then ZG.eq e ⟨3, 0⟩ else ZG.eq e ZG.zero
  let okP5Struct := (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      let eij := nthD (nthD P5 i []) j 0
      let eji := nthD (nthD P5 j []) i 0
      intEq eij eji && (if i == j then intEq eij 0 else intEq (eij * eij) 1)
  let P5_2 := matMulI 5 P5 P5
  let P5_3 := matMulI 5 P5_2 P5
  let trP5_2 := (List.range 5).foldl (fun s i => s + nthD (nthD P5_2 i []) i 0) 0
  let okP5Cub := intEq trP5_2 20 && (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      intEq (nthD (nthD P5_3 i []) j 0) (5 * nthD (nthD P5 i []) j 0)
  okS4Struct && okS4Sq && okP5Struct && okP5Cub

-- Explicit signed distance matrices on K_{4,4} (half-gap) and K_{2,2,2} (quarter-gap family)
def DK44 : List (List Int) := [
  [ 0,  2,  2,  2,  1,  1, -1, -1],
  [ 2,  0,  2,  2,  1,  1, -1, -1],
  [ 2,  2,  0,  2, -1, -1,  1,  1],
  [ 2,  2,  2,  0, -1, -1,  1,  1],
  [ 1,  1, -1, -1,  0,  2,  2,  2],
  [ 1,  1, -1, -1,  2,  0,  2,  2],
  [-1, -1,  1,  1,  2,  2,  0,  2],
  [-1, -1,  1,  1,  2,  2,  2,  0]
]

def DK222 : List (List Int) := [
  [ 0,  2, -1, -1, -1, -1],
  [ 2,  0, -1, -1, -1, -1],
  [-1, -1,  0,  2, -1, -1],
  [-1, -1,  2,  0, -1, -1],
  [-1, -1, -1, -1,  0,  2],
  [-1, -1, -1, -1,  2,  0]
]

-- Explicit real K_6 witness A_6 = 2*A(C_6) - (J_6 - I_6): spectrum {3^(2), -1^(3), -3^(1)}, partial_2^R(K_6) = 2/5
def A6C6 : List (List Int) := [
  [ 0,  1, -1, -1, -1,  1],
  [ 1,  0,  1, -1, -1, -1],
  [-1,  1,  0,  1, -1, -1],
  [-1, -1,  1,  0,  1, -1],
  [-1, -1, -1,  1,  0,  1],
  [ 1, -1, -1, -1,  1,  0]
]

def checkSignedDistanceEigenvectors : Bool :=
  let v1 := [1, 1, 1, 1, 0, 0, 0, 0]
  let v2 := [0, 0, 0, 0, 1, 1, 1, 1]
  let ok44 := listEq intEq (matVecI DK44 v1) (v1.map (· * 6)) &&
              listEq intEq (matVecI DK44 v2) (v2.map (· * 6))
  let w1 := [1, 1, -1, -1, 0, 0]
  let w2 := [1, 1, 1, 1, -2, -2]
  let ok222 := listEq intEq (matVecI DK222 w1) (w1.map (· * 4)) &&
               listEq intEq (matVecI DK222 w2) (w2.map (· * 4))
  -- Two orthogonal eigenvectors of A6C6 with eigenvalue +3: [1, 0, -1, -1, 0, 1] and [0, 1, 1, 0, -1, -1]
  let u1 := [1, 0, -1, -1, 0, 1]
  let u2 := [0, 1,  1,  0, -1, -1]
  let okA6 := listEq intEq (matVecI A6C6 u1) (u1.map (· * 3)) &&
              listEq intEq (matVecI A6C6 u2) (u2.map (· * 3))
  ok44 && ok222 && okA6

-- Bloch simplex Gram matrix n*I_n - J_n has (n - 1)-dim positive eigenspace (eigenvalue n)
def checkBlochGramRank (n : Nat) : Bool :=
  let G : List (List Int) := (List.range n).map fun i =>
    (List.range n).map fun j => if i == j then Int.ofNat (n - 1) else -1
  let ones : List Int := (List.range n).map fun _ => 1
  let zeroOk := (List.range n).all fun i =>
    let s := (List.range n).foldl (fun acc j => acc + nthD (nthD G i []) j 0 * nthD ones j 0) 0
    intEq s 0
  let posOk := (List.range (n - 1)).all fun k =>
    let v : List Int := (List.range n).map fun j => if j == 0 then 1 else if j == k + 1 then -1 else 0
    (List.range n).all fun i =>
      let s := (List.range n).foldl (fun acc j => acc + nthD (nthD G i []) j 0 * nthD v j 0) 0
      intEq s (Int.ofNat n * nthD v i 0)
  zeroOk && posOk

end BlochQuantumDL


