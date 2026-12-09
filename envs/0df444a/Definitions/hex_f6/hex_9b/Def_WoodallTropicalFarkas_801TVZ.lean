-- Prove2me | Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ
-- name    : WoodallTropicalFarkas_801TVZ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T19:43:52.12395+00:00
-- url     : https://prove2.me/theorems/f69baa6e-af50-5c01-8df1-796ddcd0e74c
-- title:
--   Core Lean 4 Definitions for Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture** (`ARR-2026-2X9SNW6SCQ801TVZ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/WoodallTropicalFarkas.lean` ([AIRR.SCIENCE record `ARR-2026-2X9SNW6SCQ801TVZ`](https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp (tau, rho) Realizability Phase Boundary for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-2X9SNW6SCQ801TVZ, https://airr.science/papers/ARR-2026-2X9SNW6SCQ801TVZ/ â€” src/WoodallTropicalFarkas.lean (definitions)

/-
  WoodallTropicalFarkas.lean
  Standalone zero-Mathlib, zero-Classical.choice Lean 4.36.0 formalization of:
    "Automatic Hall Surplus, Exact Tropical Farkas Duality, and the Sharp
     (tau, rho) Realizability Phase Boundary for Woodall's Conjecture"

  Author: Lluis Eriksson (editor@airr.science)
  License: MIT
  Verification: lean -DwarningAsError=true WoodallTropicalFarkas.lean
-/

namespace WoodallTropicalFarkas

/-! ## Section 1: Exact Dicut Modularity & Mod-tau Uncrossing -/

/-- Exact dicut size formula for a sink-regular (tau, tau+1)-bipartite digraph:
    |delta^+(A, B)| = tau * (|A| - |B|) + |A cap S|. -/
def dicutSize (tau a b aS : Int) : Int :=
  tau * (a - b) + aS

/-! ## Section 2: The 6-Line Automatic Hall Surplus Theorem -/

/-! ## Section 3: Exact 4-Corner Binary Tropical Farkas Closure for tau = 3, rho <= 5 -/

/-- The 4-corner Boolean lattice {0,1}^2 Tropical Farkas functional Phi for tau = 3.
    Blocks indexed 0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1). -/
def phi4
    (m10 m12 m20 m21 m30 m31 m32 : Int)
    (n1 n2 n3 : Int)
    (c10 c11 c12 c20 c21 c22 c30 c31 c32 : Int)
    (b1 b2 b3 : Int) : Int :=
  (m10 + m12 + m20 + m21 + m30 + m31 + m32)
  + (b1 + b2 + 2 * b3)
  - (n1 + n2 + 2 * n3)
  - (2 * c10 + c11 + c12 + c20 + 2 * c21 + c22 + 3 * c30 + 3 * c31 + 2 * c32)

def md4_01_c1 (m20 m21 m30 m31 n0 n1 c00 c01 c02 c10 c11 c12 b0 b1 : Int) : Int :=
  (n0 + c00 + 2 * c01 + c02) + (n1 + c10 + 2 * c11 + c12) - (b0 + b1) + (m20 + m21 + m30 + m31)

def md4_02_c0 (m10 m12 m30 m32 n0 n2 c00 c01 c02 c20 c21 c22 b0 b2 : Int) : Int :=
  (n0 + 2 * c00 + c01 + c02) + (n2 + 2 * c20 + c21 + c22) - (b0 + b2) + (m10 + m12 + m30 + m32)

def md4_013_c1 (m20 m21 m23 n0 n1 n3 c00 c01 c02 c10 c11 c12 c30 c31 c32 b0 b1 b3 : Int) : Int :=
  (n0 + c00 + 2 * c01 + c02) + (n1 + c10 + 2 * c11 + c12) + (n3 + c30 + 2 * c31 + c32)
  - (b0 + b1 + b3) + (m20 + m21 + m23)

def md4_023_c0 (m10 m12 m13 n0 n2 n3 c00 c01 c02 c20 c21 c22 c30 c31 c32 b0 b2 b3 : Int) : Int :=
  (n0 + 2 * c00 + c01 + c02) + (n2 + 2 * c20 + c21 + c22) + (n3 + 2 * c30 + c31 + c32)
  - (b0 + b2 + b3) + (m10 + m12 + m13)

def md4_123_c2 (m01 m02 m03 n1 n2 n3 c10 c11 c12 c20 c21 c22 c30 c31 c32 b1 b2 b3 : Int) : Int :=
  (n1 + c10 + c11 + 2 * c12) + (n2 + c20 + c21 + 2 * c22) + (n3 + c30 + c31 + 2 * c32)
  - (b1 + b2 + b3) + (m01 + m02 + m03)

/-! ## Section 4: Universal All-tau Chain Tropical Farkas Formula -/

/-- Edge slack coefficient in the universal all-tau Chain Tropical Farkas identity:
    R_edge(tau, i, j) = tau * 1_{i > j} - 1_{i != j} + (j - i). -/
def chainEdgeSlack (tau i j : Int) : Int :=
  (if j < i then tau else 0) - (if i = j then 0 else 1) + (j - i)

/-- Color weight w(tau, i, c) = i - tau * 1_{c < i} - 1_{i != (c + 1) mod tau}. -/
def chainColorWeight (tau i c : Int) : Int :=
  i - (if c < i then tau else 0) - (if i = (if c + 1 < tau then c + 1 else 0) then 0 else 1)

/-- Minimum color weight per color c in {0 .. tau - 1}. -/
def chainColorMin (tau c : Int) : Int :=
  if c < tau - 1 then c + 1 - tau else 0

/-- Recursive sum of chainColorMin(tau, c) for c = 0 .. n - 1. -/
def sumChainMinAux (tau : Int) : Nat -> Int
  | 0 => 0
  | n + 1 => sumChainMinAux tau n + ((n : Int) + 1 - tau)

/-! ## Section 5: Exact Sharp Separation Defects & Tait Parity Law -/

end WoodallTropicalFarkas


