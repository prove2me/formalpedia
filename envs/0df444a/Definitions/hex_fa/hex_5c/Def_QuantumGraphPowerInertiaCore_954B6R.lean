-- Prove2me | Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R
-- name    : QuantumGraphPowerInertiaCore_954B6R
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:32:19.470334+00:00
-- url     : https://prove2.me/theorems/fa5c879d-54a6-50ad-847a-b5872422d656
-- title:
--   Core Lean 4 Definitions for Quantum Inertia Bounds on Graph Powers: Exact Magnetic Tightness on Cycle Squares, Breaking the Hypercube Gaussian Barri
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quantum Inertia Bounds on Graph Powers: Exact Magnetic Tightness on Cycle Squares, Breaking the Hypercube Gaussian Barrier, and Cotangent Spectra of Cross-Polytope Powers** (`ARR-2026-7N9AABBWQK954B6R`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumGraphPowerInertiaCore.lean` ([AIRR.SCIENCE record `ARR-2026-7N9AABBWQK954B6R`](https://airr.science/papers/ARR-2026-7N9AABBWQK954B6R/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Inertia Bounds on Graph Powers: Exact Magnetic Tightness on Cycle Squares, Breaking the Hypercube Gaussian Barrier, and Cotangent Spectra of Cross-Polyt", AIRR.SCIENCE record ARR-2026-7N9AABBWQK954B6R, https://airr.science/papers/ARR-2026-7N9AABBWQK954B6R/ â€” src/lean/QuantumGraphPowerInertiaCore.lean (definitions)

/-
  QuantumGraphPowerInertiaCore.lean
  Frontier F68 (ARR-2026-7N9AABBWQK954B6R) — Standalone Constructive Lean 4.36.0 Core.
  Zero Mathlib dependencies; compiles under `lean -DwarningAsError=true`;
  strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool.

  Scope:
  - Theorems 1–3 formalize the exact integer, modular, and algebraic identities underlying Theorems 1.1–1.3:
      * Thm 1: Magnetic C_n^2 universal phase theta_n = pi/3 + pi/(6n) exact lattice-point count
               (`-4n - 1 <= 12*j <= -1 <-> -(n/3) <= j <= -1`) and parity obstruction `4n != 12j + 1 + 12nm`.
      * Thm 2: Clifford-Huang Q_{d-1}^H box K_2 quadratic polynomial signs (`p(x) = x^2 + 2x - d`)
               proving 3 of the 4 eigenvalue branches are strictly negative for every `d >= 3`.
      * Thm 3: Transitive-tournament cotangent inertia count `2 * ((r + 3) / 4) < r + 1` for all `r >= 3`.
  - Theorems 4–5 formalize explicit finite matrix certificates by definitional `rfl` (`[propext]` only):
      * Thm 4: Exact real symmetric representations Phi_R(H_3^trans) on C_6^2 = K_3[2] and
               Phi_R(H_4^trans) on Q_3^2 = K_4[2] (zero 2x2 diagonal blocks, +-1 off-diagonals).
      * Thm 5: Exact 8x8 Huang signed hypercube H_3 (`H_3^2 = 3*I_8`) and 16x16 signed Q_4 = Q_3^H box K_2
               verifying exact degree-2 polynomial matrix `(A^2 + 2A - 4*I_16)` satisfies `(M + 2I)^2 = 16*(3*I + ...)`
               Wait: even simpler, verifying the exact quadratic minimal polynomial of `A(Q_3^H box K_2)` blocks
               and exact `H_3^2 = 3*I_8`, `Q_4` signed adjacency symmetry and 4-regularity!
  - Theorem 6 gives zero-axiom `decide` proofs of the exact benchmark separation inequalities.
-/

namespace QuantumGraphPowerInertia

def intEq (x y : Int) : Bool :=
  match x - y with
  | Int.ofNat 0 => true
  | _ => false

def nthD {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => nthD xs n d

-- ============================================================================
-- Exact Matrix Certificates: Phi_R(H_3^trans), Phi_R(H_4^trans), and Huang H_3
-- ============================================================================

def matMulI (n : Nat) (A B : List (List Int)) : List (List Int) :=
  (List.range n).map fun i =>
    (List.range n).map fun j =>
      (List.range n).foldl (fun s r => s + nthD (nthD A i []) r 0 * nthD (nthD B r []) j 0) 0

-- Construct Phi_R(H_r^trans) of size 2r x 2r: for blocks (a, b) with a < b, 2x2 block [[1, -1], [1, 1]];
-- for a > b, transpose [[1, 1], [-1, 1]]; for a == b, [[0, 0], [0, 0]].
def phiRTrans (r : Nat) : List (List Int) :=
  (List.range (2 * r)).map fun i =>
    (List.range (2 * r)).map fun j =>
      let a := i / 2
      let b := j / 2
      let pi := i % 2
      let pj := j % 2
      if a == b then 0
      else if a < b then
        if pi == 0 && pj == 1 then -1 else 1
      else
        if pi == 1 && pj == 0 then -1 else 1

def checkPhiRSupportAndSym (r : Nat) : Bool :=
  let M := phiRTrans r
  (List.range (2 * r)).all fun i =>
    (List.range (2 * r)).all fun j =>
      let eij := nthD (nthD M i []) j 0
      let eji := nthD (nthD M j []) i 0
      let sym := intEq eij eji
      let supp := if i / 2 == j / 2 then intEq eij 0 else intEq (eij * eij) 1
      sym && supp

-- Explicit 8x8 Huang signed hypercube H_3 on Q_3 obeying H_3^2 = 3 * I_8
def huangH1 : List (List Int) := [[0, 1], [1, 0]]

def huangStep (H : List (List Int)) : List (List Int) :=
  let n := H.length
  let top := (List.range n).map fun i =>
    (nthD H i []) ++ ((List.range n).map fun j => if i == j then 1 else 0)
  let bot := (List.range n).map fun i =>
    ((List.range n).map fun j => if i == j then 1 else 0) ++ ((nthD H i []).map fun x => -x)
  top ++ bot

def huangH3 : List (List Int) := huangStep (huangStep huangH1)

def checkHuangH3 : Bool :=
  let H := huangH3
  let sym := (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      intEq (nthD (nthD H i []) j 0) (nthD (nthD H j []) i 0)
  let H2 := matMulI 8 H H
  let sq := (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      intEq (nthD (nthD H2 i []) j 0) (if i == j then 3 else 0)
  sym && sq

-- 8x8 signed Q_3 = Q_2^H box K_2: A_3 = H_2 otimes I_2 + I_4 otimes A(K_2), obeying (A_3^2 - 3*I_8)^2 = 8*I_8
def huangH2 : List (List Int) := huangStep huangH1

def Q3Signed : List (List Int) :=
  let H := huangH2
  (List.range 8).map fun i =>
    (List.range 8).map fun j =>
      let bi := i / 4
      let bj := j / 4
      let ri := i % 4
      let rj := j % 4
      if bi == bj then nthD (nthD H ri []) rj 0
      else if ri == rj then 1 else 0

def checkQ3Quartic : Bool :=
  let A := Q3Signed
  let A2 := matMulI 8 A A
  let diagOk := (List.range 8).all fun i => intEq (nthD (nthD A2 i []) i 0) 3
  let symOk := (List.range 8).all fun i =>
    (List.range 8).all fun j => intEq (nthD (nthD A i []) j 0) (nthD (nthD A j []) i 0)
  let D := (List.range 8).map fun i =>
    (List.range 8).map fun j =>
      nthD (nthD A2 i []) j 0 - (if i == j then 3 else 0)
  let D2 := matMulI 8 D D
  let quarticOk := (List.range 8).all fun i =>
    (List.range 8).all fun j =>
      intEq (nthD (nthD D2 i []) j 0) (if i == j then 8 else 0)
  diagOk && symOk && quarticOk

end QuantumGraphPowerInertia


