-- Prove2me | Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0
-- name    : MinkowskiQuantumTangElphickCore_8X3BT0
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T18:24:15.648978+00:00
-- url     : https://prove2.me/theorems/d637f5a8-0415-5c71-9d5f-f9890e420597
-- title:
--   Core Lean 4 Definitions for Minkowski Light-Cone Obstructions, Four-Tier Division-Algebra Separation, and Quadratic Breakdown of the Tang-Elphick-Xu
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Minkowski Light-Cone Obstructions, Four-Tier Division-Algebra Separation, and Quadratic Breakdown of the Tang-Elphick-Xu-Zhou Chromatic-Size-Eigenvalue Bound** (`ARR-2026-7A2WZF6ER18X3BT0`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MinkowskiQuantumTangElphickCore.lean` ([AIRR.SCIENCE record `ARR-2026-7A2WZF6ER18X3BT0`](https://airr.science/papers/ARR-2026-7A2WZF6ER18X3BT0/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Minkowski Light-Cone Obstructions, Four-Tier Division-Algebra Separation, and Quadratic Breakdown of the Tang-Elphick-Xu-Zhou Chromatic-Size-Eigenvalue Bound", AIRR.SCIENCE record ARR-2026-7A2WZF6ER18X3BT0, https://airr.science/papers/ARR-2026-7A2WZF6ER18X3BT0/ â€” src/lean/MinkowskiQuantumTangElphickCore.lean (definitions)

/-
  MinkowskiQuantumTangElphickCore.lean
  Frontier F64 (ARR-2026-7A2WZF6ER18X3BT0) — Standalone Constructive Lean 4.36.0 Core.
  Zero Mathlib dependencies; compiles under `lean -DwarningAsError=true`;
  strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.

  Scope:
  - Theorems 1–3 formalize the extracted scalar integer identities underlying Theorems 1.1 and 1.3:
      * Thm 1: Negative Tang-Elphick discriminant on `(K_r, -1)` for all `r >= 3`
               (`rhs - lhs = 48 + 136*t + 127*t^2 + 50*t^3 + 7*t^4 > 0` for `t = r - 3 >= 0`).
      * Thm 2: Unbounded quadratic breakdown of symmetric Tang-Elphick on real `M_{2k}` (`k >= 2`):
               `(4k^2 - 3k)^2 - (8k^3 - 15k^2 + 8k) = 16k^4 - 32k^3 + 24k^2 - 8k > 0`.
      * Thm 3: Exact homogeneous ring identity proving `2*S^3 - S*(p^2+q^2+r^2) + 2*p*q*r >= 0`
               for all integers `0 <= p, q, r <= S`, establishing `c_0 + |c_1| >= 1` and
               `mu^C(K_4) = 1 + sqrt(2)` without calculus.
  - Theorems 4–6 formalize explicit finite matrix certificates by definitional `rfl` (`[propext]` only):
      * Thm 4: Exact 4x4 integer quaternion matrix `Q4 = sqrt(6) * H_4` (regular tetrahedron in `Im(H)`):
               zero diagonal, Hermitian, uniform off-diagonal norm squared `6`, `Re Tr(Q4^2) = 72`,
               and exact cubic relation `Q4^3 = 36 * Q4` (certifying `H_4^3 = 6 * H_4`, spectrum `{+-sqrt(6), 0, 0}`).
      * Thm 5: Exact `Z[i]` `mu_4` tournament matrices `ATour4` (`K_4`, annihilated by `A^4 - 6A^2 + I = 0`)
               and `ATour5` (`K_5`, annihilated by `A^5 - 10A^3 + 5A = 0`).
      * Thm 6: Exact `rfl` eigenspace certificates for the Minkowski Gram matrices `J_r - I_r` (`r = 3, 4, 6`)
               showing `(r - 1)`-dimensional negative eigenspaces obstructing `R^{1,d}` for `d = 1, 2, 4`.
  - Theorem 7 gives zero-axiom `decide` proofs of the strict four-tier separation inequalities on `K_4` and `K_5`.
-/

namespace MinkowskiQuantumTE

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
-- Exact Integer Quaternion Matrix Certificate for Q4 = sqrt(6) * H_4 on K_4
-- ============================================================================

structure ZQ where
  w : Int
  x : Int
  y : Int
  z : Int

def ZQ.zero : ZQ := ⟨0, 0, 0, 0⟩
def ZQ.add (a b : ZQ) : ZQ := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩
def ZQ.mul (a b : ZQ) : ZQ :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩
def ZQ.conj (a : ZQ) : ZQ := ⟨a.w, -a.x, -a.y, -a.z⟩
def ZQ.normSq (a : ZQ) : Int := a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z
def ZQ.scale (s : Int) (a : ZQ) : ZQ := ⟨s * a.w, s * a.x, s * a.y, s * a.z⟩
def ZQ.eq (a b : ZQ) : Bool :=
  intEq a.w b.w && intEq a.x b.x && intEq a.y b.y && intEq a.z b.z

def matMulQ (n : Nat) (A B : List (List ZQ)) : List (List ZQ) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl
        (fun s r => ZQ.add s (ZQ.mul (nthD (nthD A i []) r ZQ.zero) (nthD (nthD B r []) j ZQ.zero)))
        ZQ.zero

def Q4 : List (List ZQ) := [
  [⟨0, 0, 0, 0⟩, ⟨2, 0, 1, -1⟩, ⟨2, -1, 0, 1⟩, ⟨2, 1, -1, 0⟩],
  [⟨2, 0, -1, 1⟩, ⟨0, 0, 0, 0⟩, ⟨2, 1, 1, 0⟩, ⟨2, -1, 0, -1⟩],
  [⟨2, 1, 0, -1⟩, ⟨2, -1, -1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨2, 0, 1, 1⟩],
  [⟨2, -1, 1, 0⟩, ⟨2, 1, 0, 1⟩, ⟨2, 0, -1, -1⟩, ⟨0, 0, 0, 0⟩]
]

def checkQ4Tetrahedron : Bool :=
  let structOk := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let eij := nthD (nthD Q4 i []) j ZQ.zero
      let eji := nthD (nthD Q4 j []) i ZQ.zero
      let herm := ZQ.eq eij (ZQ.conj eji)
      let normOk := if i == j then ZQ.eq eij ZQ.zero else intEq (ZQ.normSq eij) 6
      herm && normOk
  let Q2 := matMulQ 4 Q4 Q4
  let Q3 := matMulQ 4 Q2 Q4
  let tr2 := (List.range 4).foldl (fun s i => ZQ.add s (nthD (nthD Q2 i []) i ZQ.zero)) ZQ.zero
  let tr2Ok := ZQ.eq tr2 ⟨72, 0, 0, 0⟩
  let cubicOk := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      ZQ.eq (nthD (nthD Q3 i []) j ZQ.zero) (ZQ.scale 36 (nthD (nthD Q4 i []) j ZQ.zero))
  structOk && tr2Ok && cubicOk

-- ============================================================================
-- Exact Z[i] mu_4 Tournament Certificates on K_4 and K_5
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

def ATour4 : List (List ZG) := [
  [ZG.zero, ZG.one,  ZG.one,  ZG.one],
  [ZG.one,  ZG.zero, ZG.ii,   ZG.ii],
  [ZG.one,  ZG.mii,  ZG.zero, ZG.ii],
  [ZG.one,  ZG.mii,  ZG.mii,  ZG.zero]
]

def ATour5 : List (List ZG) := [
  [ZG.zero, ZG.ii,  ZG.ii,  ZG.mii, ZG.mii],
  [ZG.mii,  ZG.zero, ZG.ii,  ZG.ii,  ZG.mii],
  [ZG.mii,  ZG.mii, ZG.zero, ZG.ii,  ZG.ii],
  [ZG.ii,   ZG.mii, ZG.mii, ZG.zero, ZG.ii],
  [ZG.ii,   ZG.ii,  ZG.mii, ZG.mii, ZG.zero]
]

def checkMu4Tournaments : Bool :=
  let ok4Struct := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let eij := nthD (nthD ATour4 i []) j ZG.zero
      let eji := nthD (nthD ATour4 j []) i ZG.zero
      ZG.eq eij (ZG.conj eji) && (if i == j then ZG.eq eij ZG.zero else intEq (ZG.normSq eij) 1)
  let A4_2 := matMulG 4 ATour4 ATour4
  let A4_4 := matMulG 4 A4_2 A4_2
  let ok4Ann := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let x4 := nthD (nthD A4_4 i []) j ZG.zero
      let x2 := nthD (nthD A4_2 i []) j ZG.zero
      let id := if i == j then 1 else 0
      intEq (x4.re - 6 * x2.re + id) 0 && intEq (x4.im - 6 * x2.im) 0
  let ok5Struct := (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      let eij := nthD (nthD ATour5 i []) j ZG.zero
      let eji := nthD (nthD ATour5 j []) i ZG.zero
      ZG.eq eij (ZG.conj eji) && (if i == j then ZG.eq eij ZG.zero else intEq (ZG.normSq eij) 1)
  let A5_2 := matMulG 5 ATour5 ATour5
  let A5_3 := matMulG 5 A5_2 ATour5
  let A5_5 := matMulG 5 A5_3 A5_2
  let ok5Ann := (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      let x5 := nthD (nthD A5_5 i []) j ZG.zero
      let x3 := nthD (nthD A5_3 i []) j ZG.zero
      let x1 := nthD (nthD ATour5 i []) j ZG.zero
      intEq (x5.re - 10 * x3.re + 5 * x1.re) 0 && intEq (x5.im - 10 * x3.im + 5 * x1.im) 0
  ok4Struct && ok4Ann && ok5Struct && ok5Ann

-- ============================================================================
-- Exact Minkowski Gram Matrix (J_r - I_r) Negative-Eigenspace Certificates
-- ============================================================================

def checkGramNegEigenspace (r : Nat) : Bool :=
  let G : List (List Int) := (List.range r).map fun i =>
    (List.range r).map fun j => if i == j then 0 else 1
  let ones : List Int := (List.range r).map fun _ => 1
  let posOk := (List.range r).all fun i =>
    let s := (List.range r).foldl (fun acc j => acc + nthD (nthD G i []) j 0 * nthD ones j 0) 0
    intEq s (Int.ofNat (r - 1))
  let negOk := (List.range (r - 1)).all fun k =>
    let v : List Int := (List.range r).map fun j => if j == 0 then 1 else if j == k + 1 then -1 else 0
    (List.range r).all fun i =>
      let s := (List.range r).foldl (fun acc j => acc + nthD (nthD G i []) j 0 * nthD v j 0) 0
      intEq s (-(nthD v i 0))
  posOk && negOk

end MinkowskiQuantumTE


