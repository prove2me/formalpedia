-- Prove2me | Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9
-- name    : Z2LgtPetzWilsonV2_9GV8T9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T14:19:03.011728+00:00
-- url     : https://prove2.me/theorems/328b62fb-9527-5d0e-86c7-9061a29cc4dc
-- title:
--   Core Lean 4 Definitions for Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometr
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Anisotropic Gap-Tension Separation** (`ARR-2026-29YZ0PQA699GV8T9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/Z2LgtPetzWilsonV2.lean` ([AIRR.SCIENCE record `ARR-2026-29YZ0PQA699GV8T9`](https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean (definitions)

/-
  Z2LgtPetzWilsonV2.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for ARR-2026-29YZ0PQA699GV8T9 v2:
  "Petz Recoverability Versus Wilson-Loop Diagnostics in 2+1D Z2 Lattice Gauge Theory:
   Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and
   Anisotropic Gap-Tension Separation"

  Zero external dependencies (pure Lean 4 Core/Init), -DwarningAsError=true, 0 sorry.
-/

namespace Z2LgtPetzWilsonV2

/-! ## Section 1: Universal Euler-Betti Duality & Link-to-Plaquette Dimension Reduction -/

def numVerts (Lx Ly : Nat) : Nat := (Lx + 1) * (Ly + 1)
def numLinksH (Lx Ly : Nat) : Nat := Lx * (Ly + 1)
def numLinksV (Lx Ly : Nat) : Nat := (Lx + 1) * Ly
def numLinks (Lx Ly : Nat) : Nat := numLinksH Lx Ly + numLinksV Lx Ly
def numPlaquettes (Lx Ly : Nat) : Nat := Lx * Ly

/-! ## Section 2: Exact Strong-Coupling Plaquette & Wilson-Loop Energetics -/

/-- Each elementary plaquette has 2 horizontal and 2 vertical boundary links; flipping
    a single plaquette from the zero-flux vacuum flips +1 -> -1 (delta = +2) on each. -/
def singlePlaquetteFlipEnergy (gh gv : Int) : Int :=
  2 * (2 * gh) + 2 * (2 * gv)

/-- An R x T rectangular Wilson excitation has R*T plaquettes contributing 2*R*T horizontal
    and 2*R*T vertical boundary incidences; the R*(T-1) interior horizontal links and
    (R-1)*T interior vertical links cancel mod 2, leaving 2*R horizontal and 2*T vertical
    excited perimeter links. -/
def rectPerimeterH (R T : Nat) : Nat := 2 * R * T - 2 * R * (T - 1)
def rectPerimeterV (R T : Nat) : Nat := 2 * R * T - 2 * (R - 1) * T

/-! ## Section 3: Exact Creutz-Ratio Perimeter & Corner Cancellation -/

/-- Anisotropic area-perimeter-corner law for -ln W(R, T). -/
def negLogW (sigma muH muV gamma R T : Int) : Int :=
  sigma * R * T + 2 * muH * R + 2 * muV * T + gamma

/-- Creutz combination chi(R, T) = -ln(W(R,T) W(R-1,T-1) / (W(R,T-1) W(R-1,T))). -/
def creutzRatio (sigma muH muV gamma R T : Int) : Int :=
  negLogW sigma muH muV gamma R T +
  negLogW sigma muH muV gamma (R - 1) (T - 1) -
  negLogW sigma muH muV gamma R (T - 1) -
  negLogW sigma muH muV gamma (R - 1) T

/-! ## Section 4: Geometric Separating Collars vs. Contiguous 1D MPS Flux-Cut Theorems -/

/-- Adjacency in the dual plaquette graph of an open Lx x 2 ladder. -/
def ladderAdj (Lx : Nat) (p q : Nat × Nat) : Prop :=
  p.1 < Lx ∧ q.1 < Lx ∧ p.2 < 2 ∧ q.2 < 2 ∧
  ((p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)) ∨
   (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)))

/-- A valid walk in the Lx x 2 plaquette graph. -/
inductive LadderWalk (Lx : Nat) : List (Nat × Nat) → Prop where
  | single (p : Nat × Nat) (hx : p.1 < Lx) (hy : p.2 < 2) : LadderWalk Lx [p]
  | cons (p q : Nat × Nat) (rest : List (Nat × Nat))
      (hadj : ladderAdj Lx p q) (hw : LadderWalk Lx (q :: rest)) :
      LadderWalk Lx (p :: q :: rest)

/-- Geometric vertical collar of width w: columns 1..w inclusive. -/
def inGeomCollar (w : Nat) (p : Nat × Nat) : Prop := 1 ≤ p.1 ∧ p.1 ≤ w

/-- Column-major 1D MPS index of plaquette (x, y) in Lx x 2: idx = 2x + y. -/
def mpsColIndex (p : Nat × Nat) : Nat := 2 * p.1 + p.2

/-- Row-snake 1D MPS index of plaquette (x, y) in Lx x 2:
    bottom row y = 0 runs left-to-right (0..Lx-1);
    top row y = 1 runs right-to-left (Lx..2Lx-1), so (0,1) has index 2*Lx - 1. -/
def mpsRowSnakeIndex (Lx : Nat) (p : Nat × Nat) : Nat :=
  if p.2 = 0 then p.1 else 2 * Lx - 1 - p.1

/-! ## Section 5: Anisotropic Constant-Gap vs. Area-Tension Decoupling & Quantum Bounds -/

/-! ## Section 6: Finite F2 Closed-Loop Incidence Certificates (decide, 0 sorry) -/

/-- Exact 2x2 open plaquette lattice (12 links, 9 vertices, 4 plaquettes):
    Links 0..5: horizontal h(0,0),h(0,1),h(0,2), h(1,0),h(1,1),h(1,2)
    Links 6..11: vertical  v(0,0),v(0,1), v(1,0),v(1,1), v(2,0),v(2,1). -/
def plaq2x2 : Fin 4 → List (Fin 12)
  | ⟨0, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩]
  | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩]
  | ⟨2, _⟩ => [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩]
  | ⟨3, _⟩ => [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩]

/-- All 9 vertex stars of the 2x2 open lattice. -/
def stars2x2 : Fin 9 → List (Fin 12)
  | ⟨0, _⟩ => [⟨0, by decide⟩, ⟨6, by decide⟩]
  | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  | ⟨2, _⟩ => [⟨2, by decide⟩, ⟨7, by decide⟩]
  | ⟨3, _⟩ => [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩]
  | ⟨4, _⟩ => [⟨1, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]
  | ⟨5, _⟩ => [⟨2, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩]
  | ⟨6, _⟩ => [⟨3, by decide⟩, ⟨10, by decide⟩]
  | ⟨7, _⟩ => [⟨4, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]
  | ⟨8, _⟩ => [⟨5, by decide⟩, ⟨11, by decide⟩]

/-- Link bit n_e(s) = XOR_{p : e in partial p} s_p for dual state s in Fin 16. -/
def linkBit2x2 (s : Fin 16) (e : Fin 12) : Bool :=
  (List.finRange 4).foldl
    (fun acc p =>
      let sBit : Bool := ((s.val >>> p.val) &&& 1) == 1
      if sBit && (plaq2x2 p).contains e then Bool.xor acc true else acc)
    false

/-- Star parity at vertex v for dual state s: false iff Gauss law G_v = +1 holds. -/
def starParity2x2 (s : Fin 16) (v : Fin 9) : Bool :=
  (stars2x2 v).foldl (fun acc e => Bool.xor acc (linkBit2x2 s e)) false

/-- Encode all 12 link bits of dual state s into a Nat bitmask. -/
def linkMask2x2 (s : Fin 16) : Nat :=
  (List.finRange 12).foldl
    (fun acc e => if linkBit2x2 s e then acc + (1 <<< e.val) else acc)
    0

/-- Exact 4x1 open plaquette ladder (13 links, 10 vertices, 4 plaquettes):
    Links 0..7: horizontal h(0,0),h(0,1), h(1,0),h(1,1), h(2,0),h(2,1), h(3,0),h(3,1)
    Links 8..12: vertical  v(0,0), v(1,0), v(2,0), v(3,0), v(4,0). -/
def plaq4x1 : Fin 4 → List (Fin 13)
  | ⟨0, _⟩ => [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩]
  | ⟨1, _⟩ => [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩]
  | ⟨2, _⟩ => [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]
  | ⟨3, _⟩ => [⟨6, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩]

def stars4x1 : Fin 10 → List (Fin 13)
  | ⟨0, _⟩ => [⟨0, by decide⟩, ⟨8, by decide⟩]
  | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨8, by decide⟩]
  | ⟨2, _⟩ => [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩]
  | ⟨3, _⟩ => [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩]
  | ⟨4, _⟩ => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩]
  | ⟨5, _⟩ => [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨10, by decide⟩]
  | ⟨6, _⟩ => [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩]
  | ⟨7, _⟩ => [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩]
  | ⟨8, _⟩ => [⟨6, by decide⟩, ⟨12, by decide⟩]
  | ⟨9, _⟩ => [⟨7, by decide⟩, ⟨12, by decide⟩]

def linkBit4x1 (s : Fin 16) (e : Fin 13) : Bool :=
  (List.finRange 4).foldl
    (fun acc p =>
      let sBit : Bool := ((s.val >>> p.val) &&& 1) == 1
      if sBit && (plaq4x1 p).contains e then Bool.xor acc true else acc)
    false

def starParity4x1 (s : Fin 16) (v : Fin 10) : Bool :=
  (stars4x1 v).foldl (fun acc e => Bool.xor acc (linkBit4x1 s e)) false

def linkMask4x1 (s : Fin 16) : Nat :=
  (List.finRange 13).foldl
    (fun acc e => if linkBit4x1 s e then acc + (1 <<< e.val) else acc)
    0

end Z2LgtPetzWilsonV2


