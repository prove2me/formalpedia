-- Prove2me | Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64
-- name    : QuantumInertiaCore_9XBB64
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T21:32:22.311241+00:00
-- url     : https://prove2.me/theorems/0fecbaea-f0b2-53c7-8026-e83a9666a489
-- title:
--   Core Lean 4 Definitions for Quantum Persistence and Connected Linear Separation of Spectral Inertia Bounds Across Real, Complex, and Quaternionic Co
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quantum Persistence and Connected Linear Separation of Spectral Inertia Bounds Across Real, Complex, and Quaternionic Connections** (`ARR-2026-243KKQHSJC9XBB64`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumInertiaCore.lean` ([AIRR.SCIENCE record `ARR-2026-243KKQHSJC9XBB64`](https://airr.science/papers/ARR-2026-243KKQHSJC9XBB64/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Persistence and Connected Linear Separation of Spectral Inertia Bounds Across Real, Complex, and Quaternionic Connections", AIRR.SCIENCE record ARR-2026-243KKQHSJC9XBB64, https://airr.science/papers/ARR-2026-243KKQHSJC9XBB64/ â€” src/lean/QuantumInertiaCore.lean (definitions)

/-
  QuantumInertiaCore.lean
  Frontier F63 (ARR-2026-243KKQHSJC9XBB64) — Standalone Constructive Lean 4.36.0 Core.
  Zero Mathlib dependencies; compiles under `lean -DwarningAsError=true`;
  strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.

  Scope:
  - Theorems 1–3 formalize the extracted scalar integer identities and polynomial IVT
    sign evaluations underlying Theorems 1.1–1.3:
      * Thm 1: Symplectic 2-blowup inertia scaling (`2*a <= 2*b -> a <= b`, ratio invariance).
      * Thm 2: Connected family `G_m = K_1 join m*(K_3 x K_2)` exact three-tier Cvetkovic
               gaps (`4m - 3m = m`, `3m - 2m = m`), Elphick-Wocjan 4-chromaticity threshold
               separation (`3m + 1 <= 2*(2m)` for `m >= 1`, strict for `m >= 2`, and
               `2*(2m) < 4m + 1` for `m >= 1`), and Schur complement positivity
               `1 + t*(2m - 1) > 0` for all `m >= 1, t >= 1`.
      * Thm 3: Exact IVT sign evaluations of the mu_4 Prism polynomial factors
               `Q(x) = x^2 + 2x - 1` and `P(x) = x^4 - 2x^3 - 4x^2 + 8x - 2`
               (including `P(-3) = 73 > 0`, certifying 4 positive and 2 negative real roots)
               and the signed Moser factor `R(x) = x^3 - 7x + 4` (2 positive, 1 negative).
  - Theorems 4–6 formalize explicit finite matrix annihilation, trace, eigenvector, Schur,
    and polynomial-factorization certificates by definitional `rfl` (`[propext]` only):
      * Thm 4: Exact Z[i] mu_4 Prism matrix `APr` (Hermitian, zero diag, unit modulus,
               support on `K_3 x K_2`, Schur vector `APr * (e2 - e5) = u` with
               `u^* * (e2 - e5) = -2`, traces `Tr(APr^2) = 18`, `Tr(APr^3) = -6`, and
               degree-6 annihilating polynomial `APr^6 - 9*APr^4 + 2*APr^3 + 18*APr^2 - 12*APr + 2*I_6 = 0`)
               AND exact real `(3, 0, 3)` Prism witness `ASym` (symmetric, support on `K_3 x K_2`,
               annihilated by `ASym^4 - 7*ASym^2 + 10*I_6 = 0`, Schur vector `ASym * (e0 + e3) = w`
               with `w^T * (e0 + e3) = 2`).
      * Thm 5: Exact real 7x7 signed Moser Spindle matrix `AMoser` (2 negative edges,
               support on Moser Spindle, two orthogonal `+1` eigenvectors, and exact
               degree-6 annihilating polynomial `(x-1)(x^2+2x-1)(x^3-7x+4) = 0`).
      * Thm 6: Exact `Z[x]` polynomial factorizations for the Prism and Moser polynomials.
  - Theorem 7 gives zero-axiom `decide` proofs of the three-tier strict separation inequalities.
-/

namespace QuantumInertia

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

/-- Theorem 3: Exact integer IVT sign evaluations certifying:
    - `Q(x) = x^2 + 2x - 1` has 1 negative root in `(-3, 0)` and 1 positive root in `(0, 1)`;
    - `P(x) = x^4 - 2x^3 - 4x^2 + 8x - 2` (`P(-3) = 73`) has 1 negative root in `(-3, 0)` and 3 positive roots in `(0,1), (1,2), (2,3)`;
    - `R(x) = x^3 - 7x + 4` (signed Moser factor) has 1 negative root in `(-3, 0)` and 2 positive roots in `(0,1), (1,3)`. -/
def evalQ (x : Int) : Int := x * x + 2 * x - 1
def evalP (x : Int) : Int := x * x * x * x - 2 * x * x * x - 4 * x * x + 8 * x - 2
def evalR (x : Int) : Int := x * x * x - 7 * x + 4

-- ============================================================================
-- Exact Gaussian-Integer Matrix Certificates over Z[i] for mu_4 Prism & Apex
-- ============================================================================

structure ZG where
  re : Int
  im : Int

def ZG.zero : ZG := ⟨0, 0⟩
def ZG.one  : ZG := ⟨1, 0⟩
def ZG.mone : ZG := ⟨-1, 0⟩
def ZG.ii   : ZG := ⟨0, 1⟩
def ZG.mii  : ZG := ⟨0, -1⟩

def ZG.add (x y : ZG) : ZG := ⟨x.re + y.re, x.im + y.im⟩
def ZG.mul (x y : ZG) : ZG := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def ZG.conj (x : ZG) : ZG := ⟨x.re, -x.im⟩
def ZG.normSq (x : ZG) : Int := x.re * x.re + x.im * x.im
def ZG.eq (x y : ZG) : Bool := intEq x.re y.re && intEq x.im y.im
def ZG.scale (s : Int) (x : ZG) : ZG := ⟨s * x.re, s * x.im⟩

def matMulG (n : Nat) (A B : List (List ZG)) : List (List ZG) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl
        (fun acc r => ZG.add acc (ZG.mul (nthD (nthD A i []) r ZG.zero) (nthD (nthD B r []) j ZG.zero)))
        ZG.zero

def matVecG (M : List (List ZG)) (v : List ZG) : List ZG :=
  M.map fun row =>
    (List.range v.length).foldl
      (fun acc j => ZG.add acc (ZG.mul (nthD row j ZG.zero) (nthD v j ZG.zero)))
      ZG.zero

def hermG (u v : List ZG) : ZG :=
  (List.range u.length).foldl
    (fun acc j => ZG.add acc (ZG.mul (ZG.conj (nthD u j ZG.zero)) (nthD v j ZG.zero)))
    ZG.zero

-- Exact mu_4 Triangular Prism adjacency matrix APr on K_3 x K_2 (triangles {0,1,2} & {3,4,5}, spokes (0,3),(1,4),(2,5)):
-- Tree edges +1; chords (1,2)=+i, (3,4)=-i, (4,5)=+1, (3,5)=+i.
def APr : List (List ZG) := [
  [ZG.zero, ZG.one,  ZG.one,  ZG.one,  ZG.zero, ZG.zero],
  [ZG.one,  ZG.zero, ZG.ii,   ZG.zero, ZG.one,  ZG.zero],
  [ZG.one,  ZG.mii,  ZG.zero, ZG.zero, ZG.zero, ZG.one ],
  [ZG.one,  ZG.zero, ZG.zero, ZG.zero, ZG.mii,  ZG.ii  ],
  [ZG.zero, ZG.one,  ZG.zero, ZG.ii,   ZG.zero, ZG.one ],
  [ZG.zero, ZG.zero, ZG.one,  ZG.mii,  ZG.one,  ZG.zero]
]

-- Exact Prism adjacency support mask (1 iff edge in K_3 x K_2)
def prismAdj : List (List Int) := [
  [0, 1, 1, 1, 0, 0],
  [1, 0, 1, 0, 1, 0],
  [1, 1, 0, 0, 0, 1],
  [1, 0, 0, 0, 1, 1],
  [0, 1, 0, 1, 0, 1],
  [0, 0, 1, 1, 1, 0]
]

def uApex : List ZG := [ZG.one, ZG.ii, ZG.mone, ZG.mii, ZG.mone, ZG.one]
def vSchur : List ZG := [ZG.zero, ZG.zero, ZG.one, ZG.zero, ZG.zero, ZG.mone]

def checkPrismMu4AndSchur : Bool :=
  let structOk := (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      let eij := nthD (nthD APr i []) j ZG.zero
      let eji := nthD (nthD APr j []) i ZG.zero
      let adj := nthD (nthD prismAdj i []) j 0
      ZG.eq eji (ZG.conj eij) && intEq (ZG.normSq eij) adj
  let uUnit := uApex.all fun z => intEq (ZG.normSq z) 1
  -- Exact Schur vector check: APr * (e2 - e5) = uApex AND uApex^* * (e2 - e5) = -2!
  let schurOk :=
    listEq ZG.eq (matVecG APr vSchur) uApex &&
    ZG.eq (hermG uApex vSchur) ⟨-2, 0⟩
  -- Exact Cayley-Hamilton check: APr^6 - 9*APr^4 + 2*APr^3 + 18*APr^2 - 12*APr + 2*I_6 = 0
  let A2 := matMulG 6 APr APr
  let A3 := matMulG 6 A2 APr
  let A4 := matMulG 6 A2 A2
  let A6 := matMulG 6 A4 A2
  let chOk := (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      let c6 := nthD (nthD A6 i []) j ZG.zero
      let c4 := ZG.scale (-9) (nthD (nthD A4 i []) j ZG.zero)
      let c3 := ZG.scale 2 (nthD (nthD A3 i []) j ZG.zero)
      let c2 := ZG.scale 18 (nthD (nthD A2 i []) j ZG.zero)
      let c1 := ZG.scale (-12) (nthD (nthD APr i []) j ZG.zero)
      let c0 : ZG := if i == j then ⟨2, 0⟩ else ZG.zero
      let tot := ZG.add c6 (ZG.add c4 (ZG.add c3 (ZG.add c2 (ZG.add c1 c0))))
      ZG.eq tot ZG.zero
  -- Trace checks confirming exact multiplicities (Tr(A)=0, Tr(A^2)=18, Tr(A^3)=-6)
  let tr2 := (List.range 6).foldl (fun s i => ZG.add s (nthD (nthD A2 i []) i ZG.zero)) ZG.zero
  let tr3 := (List.range 6).foldl (fun s i => ZG.add s (nthD (nthD A3 i []) i ZG.zero)) ZG.zero
  let trOk := ZG.eq tr2 ⟨18, 0⟩ && ZG.eq tr3 ⟨-6, 0⟩
  structOk && uUnit && schurOk && chOk && trOk

-- Exact real signed Moser Spindle (7 vertices, 2 negative edges (1,2)=(4,5)=-1) -> inertia (5, 0, 2)!
def AMoser : List (List Int) := [
  [0,  1,  1, 0,  1,  1, 0],
  [1,  0, -1, 1,  0,  0, 0],
  [1, -1,  0, 1,  0,  0, 0],
  [0,  1,  1, 0,  0,  0, 1],
  [1,  0,  0, 0,  0, -1, 1],
  [1,  0,  0, 0, -1,  0, 1],
  [0,  0,  0, 1,  1,  1, 0]
]

def moserAdj : List (List Int) := [
  [0, 1, 1, 0, 1, 1, 0],
  [1, 0, 1, 1, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 0],
  [0, 1, 1, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 1, 1],
  [1, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 1, 1, 1, 0]
]

def matMulI (n : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl (fun s r => s + nthD (nthD A i []) r 0 * nthD (nthD B r []) j 0) 0

def matVecI (M : List (List Int)) (v : List Int) : List Int :=
  M.map fun row =>
    (List.range v.length).foldl (fun s j => s + nthD row j 0 * nthD v j 0) 0

-- Two orthogonal eigenvectors of AMoser for eigenvalue +1:
-- e1 = (0, 1, -1, 0, 0, 0, 0), e2 = (0, 0, 0, 0, 1, -1, 0)
def checkMoserSigned : Bool :=
  let structOk := (List.range 7).all fun i =>
    (List.range 7).all fun j =>
      let eij := nthD (nthD AMoser i []) j 0
      let eji := nthD (nthD AMoser j []) i 0
      let adj := nthD (nthD moserAdj i []) j 0
      intEq eij eji && intEq (eij * eij) adj
  let v1 := [0, 1, -1, 0, 0, 0, 0]
  let v2 := [0, 0, 0, 0, 1, -1, 0]
  let eigOk := listEq intEq (matVecI AMoser v1) v1 && listEq intEq (matVecI AMoser v2) v2
  -- Verify minimal polynomial (x-1)(x^2+2x-1)(x^3-7x+4) = x^6 + x^5 - 10x^4 - 2x^3 + 25x^2 - 19x + 4 = 0!
  let M2 := matMulI 7 AMoser AMoser
  let M3 := matMulI 7 M2 AMoser
  let M4 := matMulI 7 M2 M2
  let M5 := matMulI 7 M4 AMoser
  let M6 := matMulI 7 M4 M2
  let mpOk := (List.range 7).all fun i =>
    (List.range 7).all fun j =>
      let val := nthD (nthD M6 i []) j 0
               + nthD (nthD M5 i []) j 0
               - 10 * nthD (nthD M4 i []) j 0
               - 2 * nthD (nthD M3 i []) j 0
               + 25 * nthD (nthD M2 i []) j 0
               - 19 * nthD (nthD AMoser i []) j 0
               + (if i == j then 4 else 0)
      intEq val 0
  structOk && eigOk && mpOk

/-- Theorem 5: Constructive `rfl` (`[propext]`) certificate proving the 2-negative-edge signed Moser
    Spindle matrix `AMoser` has two orthogonal `+1` eigenvectors and is annihilated by the degree-6
    polynomial `(x-1)(x^2+2x-1)(x^3-7x+4) = 0`, together with the real `(3, 0, 3)` Prism witness
    `ASym = [[A(K_3), I_3], [I_3, -A(K_3)]]` satisfying `ASym^4 - 7*ASym^2 + 10*I_6 = 0` and the
    exact Schur vector identity `ASym * (e0 + e3) = w = (1,1,1,1,-1,-1)^T`, `w^T * (e0 + e3) = 2`. -/
def ASym : List (List Int) := [
  [0,  1,  1,  1,  0,  0],
  [1,  0,  1,  0,  1,  0],
  [1,  1,  0,  0,  0,  1],
  [1,  0,  0,  0, -1, -1],
  [0,  1,  0, -1,  0, -1],
  [0,  0,  1, -1, -1,  0]
]

def checkASymReal : Bool :=
  let structOk := (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      let eij := nthD (nthD ASym i []) j 0
      let eji := nthD (nthD ASym j []) i 0
      let adj := nthD (nthD prismAdj i []) j 0
      intEq eij eji && intEq (eij * eij) adj
  let S2 := matMulI 6 ASym ASym
  let S4 := matMulI 6 S2 S2
  let annOk := (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      let val := nthD (nthD S4 i []) j 0
               - 7 * nthD (nthD S2 i []) j 0
               + (if i == j then 10 else 0)
      intEq val 0
  let z := [1, 0, 0, 1, 0, 0]
  let w := [1, 1, 1, 1, -1, -1]
  let schurVecOk := listEq intEq (matVecI ASym z) w
  let quad := (List.range 6).foldl (fun s i => s + nthD w i 0 * nthD z i 0) 0
  let quadOk := intEq quad 2
  structOk && annOk && schurVecOk && quadOk

-- Exact coefficient-list polynomial multiplication in Z[x] (ascending powers)
def polyMul (p q : List Int) : List Int :=
  match p, q with
  | [], _ => []
  | _, [] => []
  | _, _ =>
    let deg := p.length + q.length - 1
    (List.range deg).map fun k =>
      (List.range p.length).foldl (fun acc i =>
        if i ≤ k && k - i < q.length then
          acc + nthD p i 0 * nthD q (k - i) 0
        else acc) 0

end QuantumInertia


