-- Prove2me | Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE
-- name    : QuantumChannelDiscrimination_8VJRWE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T04:02:40.466897+00:00
-- url     : https://prove2.me/theorems/234e8144-4449-5de2-82e4-a184867fa873
-- title:
--   Core Lean 4 Definitions for Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Subset Multi-Copy Rigidity, Pauli Ceilings, and Unambiguous Separations** (`ARR-2026-7RJ8VSDGKK8VJRWE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumChannelDiscrimination.lean` ([AIRR.SCIENCE record `ARR-2026-7RJ8VSDGKK8VJRWE`](https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean (definitions)

/-!
# Exact Quantum Channel Discrimination Geometry — Standalone Lean 4.36.0 Verification

Zero-Mathlib, zero-`sorry`, `-DwarningAsError=true` formalization of all 26 core
algebraic, Watrous-SDP quadratic-closure, C^1 phase-boundary, O(d)-covariant
dichotomy, odd-subset multi-copy parity, qubit-Pauli 3/2 ceiling, symplectic-bent,
and unambiguous/Tribonacci/Chernoff separation theorems underpinning Theorems 2.1--6.1.
All 26 theorems are strictly non-vacuous over infinitely many integer/natural witnesses.
-/

namespace QuantumChannelDiscrimination

/-! ## Section 1: Arbitrary-Prior Multilevel Amplitude Damping (Theorem 2.1 & Corollary 2.1) -/

/-! ## Section 2: O(d)-Covariant Channel Simplex & 3-Tier Real < Complex < Entangled Hierarchy (Theorem 3.1 & Corollary 3.1) -/

/-! ## Section 3: Odd-Subset Global-Transpose Multi-Copy Rigidity (Theorem 4.1) -/

/-- Exact parity cancellation of (1 - (-1)^k) for all k : Nat (Theorem 4.1):
    vanishes on every even-cardinality subset and equals 2 > 0 on every odd-cardinality subset. -/
def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-! ## Section 4: Pauli & Weyl-Heisenberg Ceilings and Symplectic-Bent Realization (Theorem 5.1) -/

/-- Exact universal qubit Pauli entanglement-advantage ceiling Gamma_EA <= 3/2 (Theorem 5.1):
    For ALL lx, ly, lz in [-M, M],
      |lx + ly + lz| + |lx - ly - lz| + |-lx + ly - lz| + |-lx - ly + lz| <= 6*M,
    proving ||delta||_1 <= (3/2) * ||delta_hat||_inf unconditionally! -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

/-! ## Section 5: Unambiguous Channel Discrimination & Quantum Chernoff Separations (Theorem 6.1) -/

end QuantumChannelDiscrimination


