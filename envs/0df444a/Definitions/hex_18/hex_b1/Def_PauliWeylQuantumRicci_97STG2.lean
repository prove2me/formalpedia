-- Prove2me | Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
-- name    : PauliWeylQuantumRicci_97STG2
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T17:32:53.575388+00:00
-- url     : https://prove2.me/theorems/18b11393-60c2-5c72-93f3-c177634d1bac
-- title:
--   Core Lean 4 Definitions for Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-He
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups** (`ARR-2026-6RQ26PJ1H997STG2`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/PauliWeylQuantumRicci.lean` ([AIRR.SCIENCE record `ARR-2026-6RQ26PJ1H997STG2`](https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean (definitions)

/-
  PauliWeylQuantumRicci.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorryAx,
  zero Lean.ofReduceBool, zero Lean.trustCompiler; standard Lean 4 core axioms
  [propext, Classical.choice, Quot.sound]) for:

    "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and
     Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum
     Markov Semigroups"

  Author: Lluis Eriksson (MIT License)
-/

namespace PauliWeylQuantumRicci

/-! ## Block 1: Hyperbolic Power-Series Positivity (Theorems 2a and 3b) -/

/-! ## Block 2: Exact 3D Bloch-Ball 6-Square SOS Identity (Theorem 2a) -/

/-- The quadratic form `Q_1(v)` at `φ = 1` (center of Bloch ball), scaled by 2:
    `g2*(g2 - g1)*v2^2 + g3*(g3 - g1)*v3^2`. -/
def blochQ1 (d1 d2 w3 v2 v3 : Int) : Int :=
  let w2 := w3 + d2
  let w1 := w2 + d1
  let g1 := 2 * (w2 + w3)
  let g2 := 2 * (w1 + w3)
  let g3 := 2 * (w1 + w2)
  g2 * (g2 - g1) * (v2 * v2) + g3 * (g3 - g1) * (v3 * v3)

/-- Direct Bloch-ball lower-bound quadratic form `q0 = v^T D0 v` at `φ = 0`,
    expanded from `(1/2)(M_par G + G M_par) - g1 M_par + (r^T G r) M_iso - (1/2) dM_G`
    (scaled by 2 to clear all denominators over `Int`). -/
def blochQ0Twice (d1 d2 w3 r1 r2 r3 v1 v2 v3 : Int) : Int :=
  let w2 := w3 + d2
  let w1 := w2 + d1
  let g1 := 2 * (w2 + w3)
  let g2 := 2 * (w1 + w3)
  let g3 := 2 * (w1 + w2)
  -- (e_k x v) . r components:
  -- u1 = r2*v3 - r3*v2, u2 = r3*v1 - r1*v3, u3 = r1*v2 - r2*v1
  -- (e_k x G v) . r components:
  -- gu1 = r2*(g3*v3) - r3*(g2*v2), gu2 = r3*(g1*v1) - r1*(g3*v3), gu3 = r1*(g2*v2) - r2*(g1*v1)
  -- (e_k x v) . (G r) components:
  -- ru1 = (g2*r2)*v3 - (g3*r3)*v2, ru2 = (g3*r3)*v1 - (g1*r1)*v3, ru3 = (g1*r1)*v2 - (g2*r2)*v1
  let u1 := r2 * v3 - r3 * v2
  let u2 := r3 * v1 - r1 * v3
  let u3 := r1 * v2 - r2 * v1
  let gu1 := r2 * (g3 * v3) - r3 * (g2 * v2)
  let gu2 := r3 * (g1 * v1) - r1 * (g3 * v3)
  let gu3 := r1 * (g2 * v2) - r2 * (g1 * v1)
  let ru1 := (g2 * r2) * v3 - (g3 * r3) * v2
  let ru2 := (g3 * r3) * v1 - (g1 * r1) * v3
  let ru3 := (g1 * r1) * v2 - (g2 * r2) * v1
  let rGr := g1 * (r1 * r1) + g2 * (r2 * r2) + g3 * (r3 * r3)
  let vMisoV := (w2 + w3) * (v1 * v1) + (w1 + w3) * (v2 * v2) + (w1 + w2) * (v3 * v3)
  let symMG := 2 * (w1 * u1 * gu1 + w2 * u2 * gu2 + w3 * u3 * gu3)
  let g1Mpar := 2 * g1 * (w1 * (u1 * u1) + w2 * (u2 * u2) + w3 * (u3 * u3))
  let dMG := 2 * (w1 * u1 * ru1 + w2 * u2 * ru2 + w3 * u3 * ru3)
  symMG - g1Mpar + 2 * rGr * vMisoV - dMG

/-- Exact diagonal remainder coefficients `c1, c2, c3` (unscaled, matching SymPy). -/
def blochC1 (d1 d2 w3 r2 r3 : Int) : Int :=
  (r2 * r2) * (2 * d1 * d2 + 2 * d1 * w3 + 2 * d2 * d2 + 6 * d2 * w3 + 4 * w3 * w3) +
  (r3 * r3) * (2 * d1 * w3 + 4 * d2 * w3 + 4 * w3 * w3)

def blochC2 (d1 d2 w3 r1 r2 r3 : Int) : Int :=
  (r1 * r1) * (2 * d1 * d2 + 6 * d1 * w3 + 2 * d2 * d2 + 6 * d2 * w3 + 4 * w3 * w3) +
  (r2 * r2) * (2 * d1 * d1 + 2 * d1 * d2 + 4 * d1 * w3) +
  (r3 * r3) * (2 * d1 * d1 + 2 * d1 * d2 + 4 * d1 * w3 + 4 * d2 * w3 + 4 * w3 * w3)

def blochC3 (d1 d2 w3 r1 r2 r3 : Int) : Int :=
  (r1 * r1) * (4 * d1 * d2 + 6 * d1 * w3 + 4 * d2 * d2 + 8 * d2 * w3 + 4 * w3 * w3) +
  (r2 * r2) * (2 * d1 * d1 + 6 * d1 * d2 + 4 * d1 * w3 + 4 * d2 * d2 + 8 * d2 * w3 + 4 * w3 * w3) +
  (r3 * r3) * (2 * d1 * d1 + 6 * d1 * d2 + 4 * d1 * w3 + 4 * d2 * d2 + 4 * d2 * w3)

/-- Six-square Sum-of-Squares form (scaled by 2 to match `blochQ0Twice`). -/
def blochSOSTwice (d1 d2 w3 r1 r2 r3 v1 v2 v3 : Int) : Int :=
  let w2 := w3 + d2
  let w1 := w2 + d1
  let g1 := 2 * (w2 + w3)
  2 * (g1 * (w3 * ((r1 * v1 + r2 * v2) * (r1 * v1 + r2 * v2)) +
             w2 * ((r1 * v1 + r3 * v3) * (r1 * v1 + r3 * v3)) +
             w1 * ((r2 * v2 + r3 * v3) * (r2 * v2 + r3 * v3))) +
       blochC1 d1 d2 w3 r2 r3 * (v1 * v1) +
       blochC2 d1 d2 w3 r1 r2 r3 * (v2 * v2) +
       blochC3 d1 d2 w3 r1 r2 r3 * (v3 * v3))

/-! ## Block 3: 1-Qubit Ancilla Coherence Witness & Exact Dichotomy (Theorem 2b) -/

def ancillaA1 (w1 w2 w3 b c : Int) : Int :=
  w1 * ((b - c) * (b - c)) + w2 * ((b + c) * (b + c)) + 4 * w3 * (b * b)

def ancillaB1 (w1 w2 w3 b c : Int) : Int :=
  2 * w1 * (w1 + 2 * w3) * ((b - c) * (b - c)) +
  2 * w2 * (w2 + 2 * w3) * ((b + c) * (b + c)) +
  8 * (w3 * w3) * (b * b)

/-- Entries of the 2x2 symmetric difference matrix `D = M_B - λ1 M_A`. -/
def ancillaD00 (w1 w2 w3 : Int) : Int :=
  2 * w1 * w1 - 2 * w1 * w2 + 2 * w1 * w3 - 6 * w2 * w3

def ancillaD01 (w1 w2 w3 : Int) : Int :=
  -2 * w1 * w1 + 2 * w1 * w2 - 2 * w1 * w3 + 2 * w2 * w3

def ancillaD11 (w1 w2 w3 : Int) : Int :=
  2 * w1 * w1 - 2 * w1 * w2 + 2 * w1 * w3 + 2 * w2 * w3

/-! ## Block 4: Universal d-Dimensional Depolarizing Bound & Sandwich (Theorem 3a) -/

/-! ## Block 5: Complete Algebraic Proof of Strict K_4 Separation (Theorem 3b) -/

/-- Homogenized quartic Schur polynomial `Q(p, q)` for `K_4` at `λ = 17/2`. -/
def k4SchurQuartic (p q : Int) : Int :=
  (15 * p * p - 14 * p * q + 7 * q * q) * (15 * q * q - 8 * p * q - 3 * p * p) -
  8 * (p * p) * (q * q + 14 * p * q - 15 * p * p)

/-! ## Block 6: Non-Commutative Bochner 4-Cycle Identity & Dimension-Free CMLSI (Theorem 4) -/

end PauliWeylQuantumRicci


