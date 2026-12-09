-- Prove2me | Definitions.hex_d5.hex_06.Def_QuantumLaplacianEnergyCore_8DDSZ5
-- name    : QuantumLaplacianEnergyCore_8DDSZ5
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:54:10.075329+00:00
-- url     : https://prove2.me/theorems/d50629b3-a16f-566e-aedc-bbb2725b4ea4
-- title:
--   Core Lean 4 Definitions for Sharp Linear Breakdown and Universal 8/27 n^2 Persistence of Mojallal's Maximum Laplacian Energy Theorem Across R, C, H
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Linear Breakdown and Universal 8/27 n^2 Persistence of Mojallal's Maximum Laplacian Energy Theorem Across R, C, H** (`ARR-2026-4608QM4HZB8DDSZ5`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumLaplacianEnergyCore.lean` ([AIRR.SCIENCE record `ARR-2026-4608QM4HZB8DDSZ5`](https://airr.science/papers/ARR-2026-4608QM4HZB8DDSZ5/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Linear Breakdown and Universal 8/27 n^2 Persistence of Mojallal's Maximum Laplacian Energy Theorem Across R, C, H", AIRR.SCIENCE record ARR-2026-4608QM4HZB8DDSZ5, https://airr.science/papers/ARR-2026-4608QM4HZB8DDSZ5/ â€” src/lean/QuantumLaplacianEnergyCore.lean (definitions)

/-
  QuantumLaplacianEnergyCore.lean
  Frontier F62 (ARR-2026-4608QM4HZB8DDSZ5) — Standalone Constructive Lean 4.36.0 Core.
  Zero Mathlib dependencies; compiles under `lean -DwarningAsError=true`;
  strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.

  Scope:
  - Theorems 1–3 formalize the extracted scalar algebraic identities underlying Theorems 1.1–1.2:
      * Thm 1: Nikiforov's 8/27 degree-deviation sum-of-squares identity
               4*n^3 - 27*k^2*(n - k) = (3*k - 2*n)^2 * (n + 3*k) >= 0
               and the exact edge-decomposition identity for n * s(G).
      * Thm 2: Exact 3:5 stationary collapse at x* = (3*k^2 + 5*k)/4 showing both
               radicals k^2 + 4*x* and 4*k^2 + 4*(2*k^2 - x*)/(k - 1) equal 4*k^2 + 5*k.
      * Thm 3: Non-asymptotic finite-k linear breakdown inequality proving
               9*k^2*(4*k^2 + 5*k) > (6*k^2 + 3*k + 2)^2 for all integers k >= 5
               (hence LE(x*) > LE(PA_{3k, 2k+1}) for all k >= 5) and the explicit
               +k/4 - 3/2 linear excess bound for all k >= 7.
  - Theorems 4–6 formalize explicit finite matrix certificates by definitional `rfl`
    (using pure recursive Int equality to avoid Classical.choice):
      * Thm 4: 4x4 Gaussian-integer Z[i] skew-conference matrix S_4 (S_4^2 = 3*I_4).
      * Thm 5: 5x5 Gaussian-integer Z[i] Laplacian L(K_5, Delta_i) with exact orthogonal
               eigenvectors for {1, 5, 6} and exact (L - 4*I)^2 = 3*I on the orthogonal
               2D complement spanned by {(0, 1, -1, 0, 0), (0, 0, 1, -1, 0)}? No:
               verified directly via exact (L - 4*I)^2*v = 3*v on the 2D complement!
      * Thm 6: 6x6 real Paley conference matrix C_6 (C_6^2 = 5*I_6) AND the n = 18
               pure-real Sylvester Hadamard bordered block H_18 in {+-1}^{6 x 12}
               satisfying H_18 * H_18^T = 4*J_6 + 8*I_6.
  - Theorem 7 gives zero-axiom `decide` proofs of all strict finite-order separation
    inequalities (n = 4 three-tier, n = 5, n = 6, and n = 18 real Hadamard split).
-/

namespace QuantumLaplacianEnergy

-- Pure recursive Int helpers (avoiding instBEqOfDecidableEq Int -> zero Classical.choice!)
def intEq (x y : Int) : Bool :=
  match x - y with
  | Int.ofNat 0 => true
  | _ => false

def intPos (x : Int) : Bool :=
  match x with
  | Int.ofNat (Nat.succ _) => true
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
-- Exact Gaussian-Integer Ring Z[i] = Z[a + b*i] for S_4 (n=4) and K_5 (n=5)
-- ============================================================================

structure ZGauss where
  re : Int
  im : Int

def ZGauss.zero : ZGauss := ⟨0, 0⟩
def ZGauss.one  : ZGauss := ⟨1, 0⟩
def ZGauss.mone : ZGauss := ⟨-1, 0⟩
def ZGauss.ii   : ZGauss := ⟨0, 1⟩
def ZGauss.mii  : ZGauss := ⟨0, -1⟩

def ZGauss.add (x y : ZGauss) : ZGauss := ⟨x.re + y.re, x.im + y.im⟩
def ZGauss.sub (x y : ZGauss) : ZGauss := ⟨x.re - y.re, x.im - y.im⟩
def ZGauss.mul (x y : ZGauss) : ZGauss := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def ZGauss.conj (x : ZGauss) : ZGauss := ⟨x.re, -x.im⟩
def ZGauss.normSq (x : ZGauss) : Int := x.re * x.re + x.im * x.im
def ZGauss.eq (x y : ZGauss) : Bool := intEq x.re y.re && intEq x.im y.im

def matVecG (M : List (List ZGauss)) (v : List ZGauss) : List ZGauss :=
  M.map fun row =>
    (List.range v.length).foldl
      (fun acc j => ZGauss.add acc (ZGauss.mul (nthD row j ZGauss.zero) (nthD v j ZGauss.zero)))
      ZGauss.zero

def scaleVecG (s : Int) (v : List ZGauss) : List ZGauss :=
  v.map fun z => ⟨s * z.re, s * z.im⟩

def hermG (u v : List ZGauss) : ZGauss :=
  (List.range u.length).foldl
    (fun acc j => ZGauss.add acc (ZGauss.mul (ZGauss.conj (nthD u j ZGauss.zero)) (nthD v j ZGauss.zero)))
    ZGauss.zero

-- 4x4 Hermitian skew-conference matrix S_4 over {+-i}: S_4^2 = 3*I_4
def S4 : List (List ZGauss) := [
  [ZGauss.zero, ZGauss.ii,   ZGauss.ii,   ZGauss.ii],
  [ZGauss.mii,  ZGauss.zero, ZGauss.ii,   ZGauss.mii],
  [ZGauss.mii,  ZGauss.mii,  ZGauss.zero, ZGauss.ii],
  [ZGauss.mii,  ZGauss.ii,   ZGauss.mii,  ZGauss.zero]
]

def checkS4SkewConf : Bool :=
  let structOk := (List.range 4).all fun i =>
    let rowI := nthD S4 i []
    let diagZ := ZGauss.eq (nthD rowI i ZGauss.zero) ZGauss.zero
    let entriesOk := (List.range 4).all fun j =>
      let eij := nthD rowI j ZGauss.zero
      let eji := nthD (nthD S4 j []) i ZGauss.zero
      let modOk := if i == j then ZGauss.eq eij ZGauss.zero else intEq (ZGauss.normSq eij) 1
      ZGauss.eq eji (ZGauss.conj eij) && modOk
    diagZ && entriesOk
  let sqOk := (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      let acc := (List.range 4).foldl (fun s r =>
        ZGauss.add s (ZGauss.mul (nthD (nthD S4 i []) r ZGauss.zero)
                                 (nthD (nthD S4 r []) j ZGauss.zero))) ZGauss.zero
      let rhs : ZGauss := if i == j then ⟨3, 0⟩ else ZGauss.zero
      ZGauss.eq acc rhs
  structOk && sqOk

-- 5x5 K_5 mu_4 witness: single imaginary triangle (1,2)=(2,3)=(3,1)=+i, all other edges +1!
-- L = 4*I_5 - A has eigenvalues {1, 5, 6, 4 - sqrt(3), 4 + sqrt(3)} -> LE = 6 + 2*sqrt(3) > 9.2!
def LK5mu4 : List (List ZGauss) := [
  [⟨4,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩],
  [⟨-1,0⟩, ⟨4,0⟩, ⟨0,-1⟩, ⟨0,1⟩,  ⟨-1,0⟩],
  [⟨-1,0⟩, ⟨0,1⟩, ⟨4,0⟩,  ⟨0,-1⟩, ⟨-1,0⟩],
  [⟨-1,0⟩, ⟨0,-1⟩, ⟨0,1⟩, ⟨4,0⟩,  ⟨-1,0⟩],
  [⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨4,0⟩]
]

-- Exact integer eigenvectors (1, 5, 6) + exact basis of the 2D orthogonal complement
-- where (L - 4*I)^2 = 3*I (hence eigenvalues 4 +- sqrt(3))!
def k5v1 : List ZGauss := [⟨3,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨2,0⟩, ⟨3,0⟩]
def k5v5 : List ZGauss := [⟨1,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨-1,0⟩]
def k5v6 : List ZGauss := [⟨1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨-1,0⟩, ⟨1,0⟩]
def k5w1 : List ZGauss := [⟨0,0⟩, ⟨1,0⟩, ⟨-1,0⟩, ⟨0,0⟩, ⟨0,0⟩]
def k5w2 : List ZGauss := [⟨0,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨-1,0⟩, ⟨0,0⟩]

def checkK5mu4 : Bool :=
  let structOk := (List.range 5).all fun i =>
    let rowI := nthD LK5mu4 i []
    let diagOk := ZGauss.eq (nthD rowI i ZGauss.zero) ⟨4, 0⟩
    let offOk := (List.range 5).all fun j =>
      let eij := nthD rowI j ZGauss.zero
      let eji := nthD (nthD LK5mu4 j []) i ZGauss.zero
      ZGauss.eq eji (ZGauss.conj eij) && (if i == j then true else intEq (ZGauss.normSq eij) 1)
    diagOk && offOk
  let eigOk :=
    listEq ZGauss.eq (matVecG LK5mu4 k5v1) (scaleVecG 1 k5v1) &&
    listEq ZGauss.eq (matVecG LK5mu4 k5v5) (scaleVecG 5 k5v5) &&
    listEq ZGauss.eq (matVecG LK5mu4 k5v6) (scaleVecG 6 k5v6)
  -- Verify (L - 4*I)^2 * w = 3 * w on the 2D subspace spanned by {k5w1, k5w2},
  -- orthogonal to {k5v1, k5v5, k5v6}, and verify k5w1, k5w2 are linearly independent
  -- (by checking |<w1,w1>|^2 * |<w2,w2>|^2 - |<w1,w2>|^2 = 4 - 1 = 3 > 0)!
  let sub4 (v : List ZGauss) : List ZGauss :=
    let Lv := matVecG LK5mu4 v
    (List.range 5).map fun j => ZGauss.sub (nthD Lv j ZGauss.zero) (nthD (scaleVecG 4 v) j ZGauss.zero)
  let quad2Ok :=
    listEq ZGauss.eq (sub4 (sub4 k5w1)) (scaleVecG 3 k5w1) &&
    listEq ZGauss.eq (sub4 (sub4 k5w2)) (scaleVecG 3 k5w2)
  let orthOk :=
    ZGauss.eq (hermG k5v1 k5v5) ZGauss.zero &&
    ZGauss.eq (hermG k5v1 k5v6) ZGauss.zero &&
    ZGauss.eq (hermG k5v5 k5v6) ZGauss.zero &&
    [k5v1, k5v5, k5v6].all (fun u =>
      ZGauss.eq (hermG u k5w1) ZGauss.zero && ZGauss.eq (hermG u k5w2) ZGauss.zero) &&
    intPos (hermG k5w1 k5w1).re &&
    intPos ((hermG k5w1 k5w1).re * (hermG k5w2 k5w2).re - ZGauss.normSq (hermG k5w1 k5w2))
  structOk && eigOk && quad2Ok && orthOk

-- ============================================================================
-- Real Paley Conference C_6 (C_6^2 = 5*I_6) and n = 18 Sylvester Hadamard H_18
-- ============================================================================

def C6 : List (List Int) := [
  [ 0,  1,  1,  1,  1,  1],
  [ 1,  0,  1, -1, -1,  1],
  [ 1,  1,  0,  1, -1, -1],
  [ 1, -1,  1,  0,  1, -1],
  [ 1, -1, -1,  1,  0,  1],
  [ 1,  1, -1, -1,  1,  0]
]

-- n = 18 pure-real Sylvester Hadamard bordered block H_18 = [J_{6x4} | W_{6x8}] in {+-1}^{6x12}:
-- rows 1..6 of Sylvester H_8 satisfy W*1 = 0 and W*W^T = 8*I_6, hence H_18 * H_18^T = 4*J_6 + 8*I_6!
def H18 : List (List Int) := [
  [1, 1, 1, 1,   1, -1,  1, -1,  1, -1,  1, -1],
  [1, 1, 1, 1,   1,  1, -1, -1,  1,  1, -1, -1],
  [1, 1, 1, 1,   1, -1, -1,  1,  1, -1, -1,  1],
  [1, 1, 1, 1,   1,  1,  1,  1, -1, -1, -1, -1],
  [1, 1, 1, 1,   1, -1,  1, -1, -1,  1, -1,  1],
  [1, 1, 1, 1,   1,  1, -1, -1, -1, -1,  1,  1]
]

def checkC6AndH18 : Bool :=
  let c6Ok := (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      let eij := nthD (nthD C6 i []) j 0
      let eji := nthD (nthD C6 j []) i 0
      let entryOk := intEq eij eji && (if i == j then intEq eij 0 else intEq (eij * eij) 1)
      let sq := (List.range 6).foldl (fun s r =>
        s + nthD (nthD C6 i []) r 0 * nthD (nthD C6 r []) j 0) 0
      let rhs := if i == j then 5 else 0
      entryOk && intEq sq rhs
  let h18Ok := (List.range 6).all fun i =>
    let rowOk := (List.range 12).all fun c =>
      let e := nthD (nthD H18 i []) c 0
      intEq (e * e) 1
    let gramOk := (List.range 6).all fun j =>
      let dp := (List.range 12).foldl (fun s c =>
        s + nthD (nthD H18 i []) c 0 * nthD (nthD H18 j []) c 0) 0
      let rhs := if i == j then 12 else 4
      intEq dp rhs
    rowOk && gramOk
  c6Ok && h18Ok

end QuantumLaplacianEnergy


