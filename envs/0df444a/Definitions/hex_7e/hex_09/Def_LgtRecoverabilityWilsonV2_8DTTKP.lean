-- Prove2me | Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP
-- name    : LgtRecoverabilityWilsonV2_8DTTKP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T06:05:53.607102+00:00
-- url     : https://prove2.me/theorems/7e091237-8acf-587c-9d24-120fae77c755
-- title:
--   Core Lean 4 Definitions for Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics** (`ARR-2026-4P264G2DC08DTTKP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/LgtRecoverabilityWilsonV2.lean` ([AIRR.SCIENCE record `ARR-2026-4P264G2DC08DTTKP`](https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean (definitions)

/-
  LgtRecoverabilityWilsonV2.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for ARR-2026-4P264G2DC08DTTKP v2:
  "Recoverability Length Scales, Center Duality, and Wilson Loops in 2D Z2 Lattice Gauge Theory"

  Zero external dependencies (pure Lean 4 Core/Init), -DwarningAsError=true, 0 sorry.
-/

namespace LgtRecoverabilityWilsonV2

/-! ## Group I: Lattice Gauge Topology, Euler-Betti Counts & Creutz Cancellation -/

/-- Negative log Wilson loop model: -ln W(R, T) = c0 + mu * 2*(R + T) + sigma * R * T. -/
def negLogWilson (c0 mu sigma R T : Int) : Int :=
  c0 + mu * (2 * (R + T)) + sigma * (R * T)

/-! ## Group II: Elementary Discrete / Order Sanity Lemmas -/

/-! ## Group I (Finite F2 Incidence Certificates via kernel `decide`, 0 sorry) -/

/-- Popcount parity (mod 2) of a bounded Nat bitmask over n bits. -/
def parityBits (n : Nat) (x : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => (parityBits k (x >>> 1) + (x &&& 1)) % 2

/-- Bitmask of plaquette (x, y) on an Lx x Ly periodic 2D torus (2*Lx*Ly links). -/
def torusPlaqMask (Lx Ly x y : Nat) : Nat :=
  let h0 := (y % Ly) * Lx + (x % Lx)
  let h1 := ((y + 1) % Ly) * Lx + (x % Lx)
  let v0 := Lx * Ly + (y % Ly) * Lx + (x % Lx)
  let v1 := Lx * Ly + (y % Ly) * Lx + ((x + 1) % Lx)
  (1 <<< h0) ^^^ (1 <<< h1) ^^^ (1 <<< v0) ^^^ (1 <<< v1)

/-- Bitmask of Gauss star G_(x,y) on an Lx x Ly periodic 2D torus (2*Lx*Ly links). -/
def torusStarMask (Lx Ly x y : Nat) : Nat :=
  let h0 := (y % Ly) * Lx + (x % Lx)
  let hL := (y % Ly) * Lx + ((x + Lx - 1) % Lx)
  let v0 := Lx * Ly + (y % Ly) * Lx + (x % Lx)
  let vD := Lx * Ly + ((y + Ly - 1) % Ly) * Lx + (x % Lx)
  (1 <<< h0) ^^^ (1 <<< hL) ^^^ (1 <<< v0) ^^^ (1 <<< vD)

/-- Non-contractible electric-flux loops Phi_x, Phi_y on the 4x2 Torus (16 links). -/
def torus4x2PhiY : Nat := (1 <<< 0) ^^^ (1 <<< 4)
def torus4x2PhiX : Nat := (1 <<< 8) ^^^ (1 <<< 9) ^^^ (1 <<< 10) ^^^ (1 <<< 11)
def torus4x2ColMask (x : Nat) : Nat :=
  (1 <<< x) ^^^ (1 <<< (4 + x)) ^^^ (1 <<< (8 + x)) ^^^ (1 <<< (12 + x))

/-- 13-link open 4x1 ladder (v1 testbed: 2 x 5 = 10 vertices, 4 plaquettes):
    Links 0..3: bottom horiz (x=0..3); Links 4..7: top horiz (x=0..3); Links 8..12: vert rungs (x=0..4).
    Exact link count is E = 4 + 4 + 5 = 13 (correcting v1's "14 links" typographical error). -/
def ladder4x1PlaqMask (p : Nat) : Nat :=
  (1 <<< p) ^^^ (1 <<< (4 + p)) ^^^ (1 <<< (8 + p)) ^^^ (1 <<< (9 + p))

def ladder4x1StarMask (v : Nat) : Nat :=
  -- v in 0..4: bottom vertices (x=0..4); v in 5..9: top vertices (x=0..4)
  if v < 5 then
    let x := v
    let mV := 1 <<< (8 + x)
    let mR := if x < 4 then (1 <<< x) else 0
    let mL := if 0 < x then (1 <<< (x - 1)) else 0
    mV ^^^ mR ^^^ mL
  else
    let x := v - 5
    let mV := 1 <<< (8 + x)
    let mR := if x < 4 then (1 <<< (4 + x)) else 0
    let mL := if 0 < x then (1 <<< (4 + x - 1)) else 0
    mV ^^^ mR ^^^ mL

end LgtRecoverabilityWilsonV2


