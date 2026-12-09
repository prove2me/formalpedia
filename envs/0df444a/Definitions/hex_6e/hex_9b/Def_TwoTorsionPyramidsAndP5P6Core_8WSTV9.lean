-- Prove2me | Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9
-- name    : TwoTorsionPyramidsAndP5P6Core_8WSTV9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T03:54:13.576234+00:00
-- url     : https://prove2.me/theorems/6e9b0704-c99a-5b72-acc3-fa0a68bb8c4b
-- title:
--   Core Lean 4 Definitions for Universal Odd-k Nonsingular 2-Elementary Torsion Pyramids and Complete Closed-Form Integral Smith Normal Forms of D(P_n^
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Odd-k Nonsingular 2-Elementary Torsion Pyramids and Complete Closed-Form Integral Smith Normal Forms of D(P_n^5) and D(P_n^6)** (`ARR-2026-771SF3VWNH8WSTV9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TwoTorsionPyramidsAndP5P6Core.lean` ([AIRR.SCIENCE record `ARR-2026-771SF3VWNH8WSTV9`](https://airr.science/papers/ARR-2026-771SF3VWNH8WSTV9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Nonsingular 2-Elementary Torsion Pyramids and Complete Closed-Form Integral Smith Normal Forms of D(P_n^5) and D(P_n^6)", AIRR.SCIENCE record ARR-2026-771SF3VWNH8WSTV9, https://airr.science/papers/ARR-2026-771SF3VWNH8WSTV9/ â€” src/lean/TwoTorsionPyramidsAndP5P6Core.lean (definitions)

/-
TwoTorsionPyramidsAndP5P6Core.lean
Frontier F84 (ARR-2026-771SF3VWNH8WSTV9) — Strictly constructive Lean 4.36.0 core
(zero Mathlib, zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool).

Public theorems proved in this module:
  1. `thm1_odd_2torsion_wing_and_nonsingularity_universal`:
     Universal arithmetic core of Theorem 2.3 and Corollary 2.4 (odd-k nonsingular
     width-(2g - 1) 2-elementary torsion pyramids): for every q : Nat, g >= 2 with
     g | (q + 1), any integer orbit weight c (dual weight c+ = 2 - c), and every
     1 <= d <= g - 1:
       (a) dual-weight sum c + (2 - c) = 2;
       (b) universal oddness of w- = 1 - c * (q + 1) and w+ = 1 - (2 - c) * (q + 1)
           whenever (q + 1) is even or c is even;
       (c) strict non-vanishing Lambda+(d) != 0 and Lambda-(d) != 0 across the entire
           window 1 <= d <= g - 1 (via modular residue mod (q + 1));
       (d) half-period specialization c = 1: Lambda+(d) = (d + 1)*(q + 1) + d and
           Lambda-(d) = (d + 1)*(q + 1) - d.
  2. `thm2_k5_halfperiod_and_special_universal`:
     Universal affine-linear identities for D(P_n^5) across all t : Nat:
       (a) exact half-period width-7 2-torsion pyramid (r = 13..19, q + 1 = 4*(2*t + 1))
           matching Theorem 3.1;
       (b) exact 3x3 Schur-reduction determinants for the special residues r = 6 (16*t + 4)
           and r = 26 (16*t + 12), and exact linear factor 4*t + 2 for r = 9, 23.
  3. `thm3_k6_special_and_sporadic_universal`:
     Universal polynomial identities for D(P_n^6) across all t : Nat:
       (a) exact 2x2 determinant for r = 10: (-1)*(-1) - (-2)*(t : Int) = 2*t + 1;
       (b) exact divisibility (3*t + 1) | (15*t + 5) (r = 5) and (3*t + 2) | (15*t + 10) (r = 15);
       (c) sporadic nullity law for r = 12: 5*t*t + 3*t = 0 <-> t = 0.
  4. `thm4_finite_exact_certificates`:
     Zero-axiom `decide` verification of concrete wing invariants and D(P_n^5) / D(P_n^6)
     boundary certificates.
-/

namespace TwoTorsionPyramidsAndP5P6Core

/-- Positive-wing invariant Lambda_+(q, c, d) = (1 + c * d) * (q + 1) + d. -/
def lambdaPos (q : Nat) (c : Int) (d : Nat) : Int :=
  (1 + c * (d : Int)) * ((q + 1 : Nat) : Int) + (d : Int)

/-- Negative-wing invariant Lambda_-(q, c, d) = (1 + (2 - c) * d) * (q + 1) - d. -/
def lambdaNeg (q : Nat) (c : Int) (d : Nat) : Int :=
  (1 + (2 - c) * (d : Int)) * ((q + 1 : Nat) : Int) - (d : Int)

/-- Coupling entry w_-(q, c) = 1 - c * (q + 1). -/
def wMinus (q : Nat) (c : Int) : Int :=
  1 - c * ((q + 1 : Nat) : Int)

/-- Dual coupling entry w_+(q, c) = 1 - (2 - c) * (q + 1). -/
def wPlus (q : Nat) (c : Int) : Int :=
  1 - (2 - c) * ((q + 1 : Nat) : Int)

end TwoTorsionPyramidsAndP5P6Core


