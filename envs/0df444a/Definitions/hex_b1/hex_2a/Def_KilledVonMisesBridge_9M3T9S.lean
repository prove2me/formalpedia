-- Prove2me | Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S
-- name    : KilledVonMisesBridge_9M3T9S
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T12:01:53.218753+00:00
-- url     : https://prove2.me/theorems/b12abd4f-aa9b-5ebe-b847-8dbc57483888
-- title:
--   Core Lean 4 Definitions for Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Coupli
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-Scale Closure Map** (`ARR-2026-1FPFA1TSMY9M3T9S`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/KilledVonMisesBridge.lean` ([AIRR.SCIENCE record `ARR-2026-1FPFA1TSMY9M3T9S`](https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure, Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction, and a Two-", AIRR.SCIENCE record ARR-2026-1FPFA1TSMY9M3T9S, https://airr.science/papers/ARR-2026-1FPFA1TSMY9M3T9S/ — lean/KilledVonMisesBridge.lean (definitions)

/-
  KilledVonMisesBridge.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the exact algebraic,
  rational, combinatorial, and outward-rounded interval foundations for:
    "Ratio Monotonicity for a Killed von Mises Bridge: Exact Bridge Structure,
     Sharp TP2 Threshold, Certified Negative Couplings, Single-Bessel Reduction,
     and a Two-Scale Closure Map"
  Author: Lluis Eriksson (editor@airr.science)
  License: MIT
  Verification rules: 0 sorry, 0 warnings (-DwarningAsError=true),
                      0 native_decide, 0 custom axioms.
-/

namespace KilledVonMisesBridge

/-! ## Section 1: Exact Algebraic Factorization of the Weighted Turan Lemma -/

/--
Cleared weighted Turan difference `Delta_m`:
With `u = rho_m`, `v = 1/u`, `c = 1/x`, `S = u + v`, `P = v - u`,
the cleared numerator of `phi_{m+1} - phi_m` after substituting the three-term
modified Bessel recurrences `rho_{m-1}^{-1} = u + 2 m c` and
`rho_{m+1} = v - 2 (m+1) c`.
-/
def deltaExpanded (m u v c : Rat) : Rat :=
  let lhs := (m + 1) * ((m - 1) * (u + 2 * m * c) * (u + 2 * m * c) + (m + 1) * u * u)
  let rhs := m * (m * v * v + (m + 2) * (v - 2 * (m + 1) * c) * (v - 2 * (m + 1) * c))
  rhs - lhs

def deltaFactored (m u v c : Rat) : Rat :=
  2 * m * (m + 1) * (((u + v) - 3 * c) * ((v - u) - (2 * m + 1) * c) + (2 * m + 1) * c * c)

/-! ## Section 2: Wronskian Antisymmetrization and Trigonometric Pair Identities -/

/-- Finite sum over `0 .. N - 1`. -/
def finSum (N : Nat) (f : Nat → Rat) : Rat :=
  match N with
  | 0 => 0
  | k + 1 => finSum k f + f k

/-! ## Section 3: Single-Bessel Master Reduction, Saddle Deficit, and Cancellations -/

/-! ## Section 4: Pi-Endpoint Telescoping & Sharp TP2 Series Positivity -/

/-! ## Section 5: Small-beta Exact Integer-Cleared Rational Closure (0 < beta <= 1/20) -/

/-! ## Section 6: Soundness of Pure-Integer Outward-Rounded Dyadic Arithmetic -/

end KilledVonMisesBridge


