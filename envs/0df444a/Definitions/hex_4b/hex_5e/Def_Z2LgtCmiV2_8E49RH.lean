-- Prove2me | Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH
-- name    : Z2LgtCmiV2_8E49RH
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T17:05:37.315273+00:00
-- url     : https://prove2.me/theorems/4b5eb305-6854-5673-ba47-5734f96874ae
-- title:
--   Core Lean 4 Definitions for Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchma
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/Z2LgtCmiV2.lean` ([AIRR.SCIENCE record `ARR-2026-6XR3EE53GH8E49RH`](https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean (definitions)

/-
  Z2LgtCmiV2.lean — Standalone Mathlib-free Lean 4.36.0 formalization for
  ARR-2026-6XR3EE53GH8E49RH v2:
  "Exact Closed-Loop Dual Verification of Conditional Mutual Information,
   Pure-State Saturation, and Quantum Markov Recovery in Finite-Lattice Z2 Gauge Theory"

  Scope honestly declared:
  - Universal combinatorial/geometric lattice theorems prove the open rectangular
    Euler/Betti identity (E - V + 1 = P for all nx, ny : Nat), universal [G_v, B_p] = 0
    even-intersection commutativity across arbitrary (nx, ny), and global star
    edge-incidence parity (prod_v G_v = I).
  - Integer-level algebraic skeletons (Mathlib-free, taking Schmidt/log/gap hypotheses
    as inputs over Int) check pure-state CMI saturation, two-sided complement symmetry,
    root-vs-squared fidelity bound equivalence, the Sigma_B scaling obstruction on
    integer witnesses, electric-center non-negativity split, and crossover non-monotonicity.
  - Finite certificates verify concrete 2x2 (12 links) and 3x2 (17 links) lattice
    incidences, arithmetic on hardcoded stabilizer-limit ln(2) CMI exponent tuples
    (whose Hilbert-space projector derivations live in Python Suite A), exact integer
    16x16 dual Hamiltonian symmetry and Gershgorin lower bound >= -64 on 4*H_dual(1),
    and exact 8! = 40320.
  - Continuous spectral diagonalization, reduced density matrices, real-interval log
    identities, and rational Cayley/Weyl/Ostrowski bounds are verified by Python
    (scripts/verify_z2_lgt_cmi_v2.py).
-/

namespace Z2LgtCmiV2

-- ============================================================
-- 1. Pure-State CMI Saturation & Complement Symmetry (Thms 1-2)
-- ============================================================

-- ============================================================
-- 2. Fidelity Convention & Sigma_B Scaling Obstruction (Thms 3-4)
-- ============================================================

-- ============================================================
-- 3. Universal Open Rectangular Z2 Lattice Geometry (Thms 5-9)
-- ============================================================

def starHitsH (vx vy ex ey : Nat) : Nat :=
  if ey == vy && (ex == vx || ex + 1 == vx) then 1 else 0

def starHitsV (vx vy ex ey : Nat) : Nat :=
  if ex == vx && (ey == vy || ey + 1 == vy) then 1 else 0

def plaqHitsH (px py ex ey : Nat) : Nat :=
  if ex == px && (ey == py || ey == py + 1) then 1 else 0

def plaqHitsV (px py ex ey : Nat) : Nat :=
  if ey == py && (ex == px || ex == px + 1) then 1 else 0

-- Exact shared edge count on Z^2 between vertex star (vx, vy) and plaquette (px, py)
def starPlaqShared (vx vy px py : Nat) : Nat :=
  (if vx == px && vy == py then
      starHitsH vx vy px py * plaqHitsH px py px py +
      starHitsV vx vy px py * plaqHitsV px py px py
   else 0) +
  (if vx == px + 1 && vy == py then
      starHitsH vx vy px py * plaqHitsH px py px py +
      starHitsV vx vy (px + 1) py * plaqHitsV px py (px + 1) py
   else 0) +
  (if vx == px && vy == py + 1 then
      starHitsH vx vy px (py + 1) * plaqHitsH px py px (py + 1) +
      starHitsV vx vy px py * plaqHitsV px py px py
   else 0) +
  (if vx == px + 1 && vy == py + 1 then
      starHitsH vx vy px (py + 1) * plaqHitsH px py px (py + 1) +
      starHitsV vx vy (px + 1) py * plaqHitsV px py (px + 1) py
   else 0)

-- ============================================================
-- 4. Factorial Spearman Denominator & Crossover Non-Monotonicity
-- ============================================================

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

-- ============================================================
-- 5. Kernel `decide` Certificates (C1, C2, C3)
-- ============================================================

-- Explicit open rectangular incidence table builder (for small nx, ny)
def rectEdgeIndexH (nx ex ey : Nat) : Nat := ey * nx + ex
def rectEdgeIndexV (nx ny ex ey : Nat) : Nat := nx * (ny + 1) + ey * (nx + 1) + ex

def checkAllRectStarPlaqEven (nx ny : Nat) : Bool :=
  (List.range (nx + 1)).all fun vx =>
    (List.range (ny + 1)).all fun vy =>
      (List.range nx).all fun px =>
        (List.range ny).all fun py =>
          let edges := [
            (true, px, py),
            (true, px, py + 1),
            (false, px, py),
            (false, px + 1, py)
          ]
          let cnt := edges.foldl (fun acc (isH, ex, ey) =>
            acc + (if isH then starHitsH vx vy ex ey else starHitsV vx vy ex ey)) 0
          (cnt == 0 || cnt == 2)

def checkAllRectEdgesDeg2 (nx ny : Nat) : Bool :=
  let hOk := (List.range nx).all fun ex =>
    (List.range (ny + 1)).all fun ey =>
      let deg := (List.range (nx + 1)).foldl (fun a vx =>
        a + (List.range (ny + 1)).foldl (fun b vy => b + starHitsH vx vy ex ey) 0) 0
      deg == 2
  let vOk := (List.range (nx + 1)).all fun ex =>
    (List.range ny).all fun ey =>
      let deg := (List.range (nx + 1)).foldl (fun a vx =>
        a + (List.range (ny + 1)).foldl (fun b vy => b + starHitsV vx vy ex ey) 0) 0
      deg == 2
  hOk && vOk

-- Certificate C1: 2x2 plaquettes (9 vertices, 12 edges, 4 plaquettes, Betti=4)

-- Stabilizer r=0 integer ln(2) CMI coefficient checks on 3x2:
--   A_L / C_R partitions across (w0, v1, h15, w2, sat): [0, 0, 2, 0, 0]
--   col0 / col2 partitions across (b0, b1, b2, sat):    [2, 1, 1, 2]
-- Exact reduced-entropy tuples (S_AB, S_BC, S_B, S_ABC) / ln(2):
def stabALExponents : List (Int × Int × Int × Int) :=
  [(2, 2, 0, 4), (2, 4, 2, 4), (4, 4, 2, 4), (2, 4, 4, 2), (2, 2, 4, 0)]

def stabColExponents : List (Int × Int × Int × Int) :=
  [(2, 2, 0, 2), (2, 2, 1, 2), (2, 2, 2, 1), (2, 2, 2, 0)]

def evalCMIExp (xs : List (Int × Int × Int × Int)) : List Int :=
  xs.map fun (ab, bc, b, abc) => ab + bc - b - abc

-- Certificate C2: 3x2 plaquettes (12 vertices, 17 edges, 6 plaquettes, Betti=6)
-- + exact stabilizer ln(2) CMI multiplicity pattern [0,0,2,0,0] and [2,1,1,2]

-- Exact 16x16 integer Hamiltonian 4*H_dual(g=1) for 2x2 plaquettes (jB=1, hE=1):
--   H_dual |f> = - sum_{p=0..3} (1 - 2 f_p) |f> - sum_{e=0..11} |f xor e2p(e)>
-- Edges -> plaquette masks on 2x2 (4 plaquettes: bits 3,2,1,0 = (0,0),(1,0),(0,1),(1,1)):
--   H-edges: (0,0)->8, (1,0)->4, (0,1)->8^2=10, (1,1)->4^1=5, (0,2)->2, (1,2)->1
--   V-edges: (0,0)->8, (1,0)->8^4=12, (2,0)->4, (0,1)->2, (1,1)->2^1=3, (2,1)->1
def dual2x2EdgeMasks : List Nat :=
  [8, 4, 10, 5, 2, 1, 8, 12, 4, 2, 3, 1]

def bitAt (x i : Nat) : Nat := (x >>> i) &&& 1

def pop4 (x : Nat) : Nat :=
  bitAt x 0 + bitAt x 1 + bitAt x 2 + bitAt x 3

def dual2x2H4Entry (i j : Nat) : Int :=
  let diag : Int := if i == j then 4 * (2 * Int.ofNat (pop4 i) - 4) else 0
  let off : Int := dual2x2EdgeMasks.foldl (fun acc m =>
    if (i ^^^ m) == j then acc - 4 else acc) 0
  diag + off

-- Verify symmetry, trace, and Gershgorin lower bound >= -16*4 = -64 on 4*H_dual(1), plus exact column sum
def checkDual2x2MatrixProps : Bool :=
  let n := 16
  let symOk := (List.range n).all fun i =>
    (List.range n).all fun j => dual2x2H4Entry i j == dual2x2H4Entry j i
  let gershOk := (List.range n).all fun i =>
    let d := dual2x2H4Entry i i
    let offSum := (List.range n).foldl (fun acc j =>
      if i == j then acc else acc + Int.natAbs (dual2x2H4Entry i j)) 0
    -- Every row has exact |diag| <= 16 and 12 off-diagonal steps of weight 4 -> sum 48 -> >= -64
    d - Int.ofNat offSum ≥ -64
  -- Wait: test ground-state variational witness [1,0,...,0] has <v|4H|v> = -16 - (4+4+...?)
  -- Actually entry(0,0) = -16, so E0 <= -4 on H_dual(1)! Wait 4*H_dual(1)[0,0] = -16 => H[0,0] = -4!
  let diag0Ok := dual2x2H4Entry 0 0 == -16
  symOk && gershOk && diag0Ok

-- Certificate C3: 2x2 dual 16x16 integer Hamiltonian properties + exact n=8 p-value numerator check

end Z2LgtCmiV2


