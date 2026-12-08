-- Prove2me | Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H
-- name    : DominoTilingCore_9H5B1H
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T07:43:11.497914+00:00
-- url     : https://prove2.me/theorems/8486ed9d-9985-560b-b620-66f91de61ba2
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure** (`ARR-2026-2R3DSVVJ2S9H5B1H`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/DominoTilingCore.lean` ([AIRR.SCIENCE record `ARR-2026-2R3DSVVJ2S9H5B1H`](https://airr.science/papers/ARR-2026-2R3DSVVJ2S9H5B1H/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure", AIRR.SCIENCE record ARR-2026-2R3DSVVJ2S9H5B1H, https://airr.science/papers/ARR-2026-2R3DSVVJ2S9H5B1H/ (DOI: 10.5281/zenodo.24646497) â€” lean/DominoTilingCore.lean (definitions)

/-
  ARR-2026-2R3DSVVJ2S9H5B1H v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Checkerboard Parity Balance for 1x2 Lattice Dominoes, Simultaneous
  Arithmetic-Progression Box Tiling, and Laurent/Polynomial Divisibility Boosting
  ((x^a - 1) | (x^(a*b) - 1)).
-/

namespace DominoTilingCore

/-! ## Section 1: Universal Checkerboard Parity Invariant for 1x2 Lattice Dominoes -/

/-- Checkerboard parity of lattice point (x, y) in Z^2: (x + y) mod 2 in {0, 1}. -/
def cellParity (x y : Int) : Int := (x + y) % 2

/-! ## Section 2: Universal Simultaneous Tiling & Disjoint-Tile Cardinality Divisibility -/

/-- Helper: total cells covered by m disjoint tiles each of size d equals m * d. -/
def sumConst : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, d => sumConst m d + d

/-! ## Section 3: Universal Laurent / Cyclotomic Divisibility Boosting -/

def ipow : Int → Nat → Int
  | _, 0 => 1
  | x, k + 1 => x * ipow x k

/-- Geometric sum 1 + z + z^2 + ... + z^(b-1). -/
def geomSum (z : Int) : Nat → Int
  | 0 => 0
  | b + 1 => geomSum z b + ipow z b

end DominoTilingCore


