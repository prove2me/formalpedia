-- Prove2me | Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V
-- name    : TwoAdicNegacyclicSubPyramidCore_8D4T6V
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T13:55:31.55788+00:00
-- url     : https://prove2.me/theorems/ae4c55a7-a918-5041-9dfc-1ae11f865147
-- title:
--   Core Lean 4 Definitions for Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dich
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D(P_n^k)** (`ARR-2026-792TMPAHVB8D4T6V`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/TwoAdicNegacyclicSubPyramidCore.lean` ([AIRR.SCIENCE record `ARR-2026-792TMPAHVB8D4T6V`](https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Terminal SNF Pyramids, Even-k Composite-h Interior Sub-Pyramids, and the Complete 2-Adic Negacyclic Dichotomy for All k-Path Distance Matrices D", AIRR.SCIENCE record ARR-2026-792TMPAHVB8D4T6V, https://airr.science/papers/ARR-2026-792TMPAHVB8D4T6V/ â€” src/lean/TwoAdicNegacyclicSubPyramidCore.lean (definitions)

/-
TwoAdicNegacyclicSubPyramidCore.lean
Frontier F83 (ARR-2026-792TMPAHVB8D4T6V) — Strictly constructive Lean 4.36.0 core
(zero Mathlib, zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool).

Public theorems proved in this module:
  1. `thm1_odd_terminal_apex_and_diagonal_arithmetic`:
     Universal odd-k period, apex index, and diagonal perturbation arithmetic:
     for every odd k = 2*r + 3 (h = 2*r + 2 even, L_k = 2*k*h) and every t : Nat,
     the apex index N0 = t*L_k + L_k - h satisfies:
       (a) N0 + w = (2*t*h + 2*h - 1)*k + (w + 1) and N0 + w = (2*t*k + 2*k - 1)*h + w
           with odd quotient (2*t*k + 2*k - 1), yielding diagonal unit pivots for 0 <= w < h;
       (b) N0 - 1 = (2*t*h + 2*h - 1)*k = (2*t*k + 2*k - 2)*h + (h - 1)
           with even quotient (2*t*k + 2*k - 2);
       (c) for 2 <= w <= h, N0 - w = (2*t*h + 2*h - 2)*k + (k + 1 - w)
           = (2*t*k + 2*k - 2)*h + (h - w) with the same even quotient.
  2. `thm2_orbit_sign_and_2adic_dichotomy`:
     Universal orbit-closing sign dichotomy governing the negacyclic block N_q^{(h)}:
     for all k >= 2 (h = k - 1), q : Nat, g = Nat.gcd (q + 1) h, m = (q + 1) / g,
     d = h / g:
       (a) m * g = q + 1, d * g = h, and m * h = (q + 1) * d;
       (b) for every even k, m * k is even (so closingFactor (m * k) = 0 and
           couplingResidue (m * k) = 0 universally);
       (c) for every odd k, closingFactor (m * k) = 0 iff m % 2 = 0 (the singular
           2-adic regime, where 2 * ((m / 2) * g) = q + 1) and closingFactor (m * k) = 2
           iff m % 2 = 1 (the nonsingular 2-elementary torsion regime).
  3. `thm3_subpyramid_window_and_carry_free_arithmetic`:
     Universal carry-free perturbation window arithmetic for both even-k width-(2g - 1)
     and odd-k singular width-(2g + 1) interior sub-pyramids:
     for any h >= 1, q : Nat, g = Nat.gcd (q + 1) h, r0 = (q + 1) % h:
       (a) g divides r0, hence r0 + w < h for every 0 <= w < g;
       (b) for every 0 <= w < g, (q*(h + 1) + 1 + w)/h = q + a0 and % h = r0 + w;
       (c) if r0 > 0 then for 1 <= w <= g, (q*(h + 1) + 1 - w)/h = q + a0 and % h = r0 - w;
           if r0 = 0 then for 1 <= w <= g, (q*(h + 1) + 1 - w)/h = q + a0 - 1 and % h = h - w.
  4. `thm4_finite_exact_certificates`:
     Zero-axiom `decide` verification of exact arithmetic certificates for concrete
     odd-k terminal pyramids, even-k composite-h sub-pyramids, and odd-k 2-adic
     negacyclic regimes.
-/

namespace TwoAdicNegacyclicSubPyramidCore

/-- Alternating sign (-1)^n : Int defined constructively by parity. -/
def altSign (n : Nat) : Int :=
  match n % 2 with
  | 0 => 1
  | _ + 1 => -1

/-- Orbit-closing factor 1 - (-1)^n : Int. -/
def closingFactor (n : Nat) : Int :=
  1 - altSign n

/-- Coupling-column telescoping residue (1 - (-1)^n) / 2 : Int. -/
def couplingResidue (n : Nat) : Int :=
  match n % 2 with
  | 0 => 0
  | _ + 1 => 1

end TwoAdicNegacyclicSubPyramidCore


