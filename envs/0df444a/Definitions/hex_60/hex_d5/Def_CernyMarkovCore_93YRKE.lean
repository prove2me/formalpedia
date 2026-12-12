-- Prove2me | Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE
-- name    : CernyMarkovCore_93YRKE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T23:33:08.960557+00:00
-- url     : https://prove2.me/theorems/60d599e4-7889-55bb-94b6-b39fef2dad02
-- title:
--   Core Lean 4 Definitions for Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic D
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata** (`ARR-2026-7FP3C6DJXT93YRKE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CernyMarkovCore.lean` ([AIRR.SCIENCE record `ARR-2026-7FP3C6DJXT93YRKE`](https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata", AIRR.SCIENCE record ARR-2026-7FP3C6DJXT93YRKE, https://airr.science/papers/ARR-2026-7FP3C6DJXT93YRKE/ (DOI: 10.5281/zenodo.24641770) — src/lean/CernyMarkovCore.lean (definitions)

/-
  CernyMarkovCore.lean — Standalone Lean 4.36.0 Algebraic Core for Frontier F7
  "Exact Harmonic Potentials, Palindromic Invariance, and Bias Phase Transitions
   for Stochastic Synchronization of Cyclic Defect-1 and Ratchet Automata"
  Author: Lluis Eriksson (editor@airr.science), AIRR.SCIENCE.
  Zero Mathlib, zero sorry, zero grind, zero custom axioms, -DwarningAsError=true.
-/

namespace CernyMarkovCore

-- ============================================================================
-- Section 1: Exact Cleared-Denominator Integer Definitions
-- ============================================================================

/-- 6 * C(k, 3) = k * (k - 1) * (k - 2) over Int. -/
def binom3x6 (k : Int) : Int :=
  k * (k - 1) * (k - 2)

/-- 2 * C(k, 2) = k * (k - 1) over Int. -/
def binom2x2 (k : Int) : Int :=
  k * (k - 1)

/-- 6 * Q^2 * [p^2 * q * T_full(C_n; p/Q)] with Q = p + q:
    6 * (C(n,3)*Q^2 + C(n-1,2)*p*Q + (n-1)*p^2). -/
def cernyFullNum6 (n p Q : Int) : Int :=
  binom3x6 n * Q * Q + 3 * binom2x2 (n - 1) * p * Q + 6 * (n - 1) * p * p

/-- 6 * Q^2 * psi(rL, rR; p/Q) with Q = p + q and g = rL + rR + 1:
    6 * [C(g,3)*Q^2 + (C(g,2) - rR)*p*Q + rR*p^2]. -/
def cernyWrapPsi6 (rL rR p Q : Int) : Int :=
  let g := rL + rR + 1
  binom3x6 g * Q * Q + 3 * (binom2x2 g - 2 * rR) * p * Q + 6 * rR * p * p

/-- 6 * Q^3 * P_{n, d}(p/Q) with Q = p + q and m = n - 1 - d:
    6 * [C(m+1,3)*Q^3 + ((m(m-1) + d(m^2+1))/2)*p*Q^2
         + ((m(d^2+2d+2) - d)/2)*p^2*Q + C(d+2,3)*p^3]. -/
def masterPoly6 (m d p Q : Int) : Int :=
  binom3x6 (m + 1) * Q * Q * Q
  + 3 * (m * (m - 1) + d * (m * m + 1)) * p * Q * Q
  + 3 * (m * (d * d + 2 * d + 2) - d) * p * p * Q
  + binom3x6 (d + 2) * p * p * p

/-- 2 * Q^2 * Q_{m, d}(p/Q) where P_{n,d} - P_{n,d+1} = (Q - p) * Q_{m,d}:
    2 * [C(m,2)*Q^2 + (m(d+2) - (m+d+4)/2)*p*Q + C(d+2,2)*p^2]. -/
def monotoneQuot2 (m d p Q : Int) : Int :=
  binom2x2 m * Q * Q + (2 * m * (d + 2) - (m + d + 4)) * p * Q + binom2x2 (d + 2) * p * p

-- ============================================================================
-- Private Helper Lemmas (Elementary Ring & Binomial Identities)
-- ============================================================================

-- ============================================================================
-- Section 2: Exact Harmonic Potential Poisson Identities for Cerny C_n (Thm 1)
-- ============================================================================

-- ============================================================================
-- Section 3: Adjacent-Swap Invariance & Universal Master Formula for C_{n, d}
-- ============================================================================

-- ============================================================================
-- Section 4: Deterministic Reset Spectrum & Pairwise Coalescence Identities
-- ============================================================================

-- ============================================================================
-- Section 5: Biased Ratchet Automaton R_n Exact Phase Transition (Theorem 4)
-- ============================================================================

end CernyMarkovCore


