-- Prove2me | Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F
-- name    : ApproxNashCore_8X7R1F
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T20:01:29.957536+00:00
-- url     : https://prove2.me/theorems/2b6dde86-e267-5012-beb6-f3b19617b314
-- title:
--   Core Lean 4 Definitions for Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria** (`ARR-2026-5N6JS427YN8X7R1F`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ApproxNashCore.lean` ([AIRR.SCIENCE record `ARR-2026-5N6JS427YN8X7R1F`](https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean (definitions)

/-
  ARR-2026-5N6JS427YN8X7R1F v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Arbitrary-Dimension Bimatrix Expected Payoffs, Best-Response Domination,
  Daskalakis-Mehta-Papadimitriou 1/2-Approximate Nash Equilibrium Existence,
  and Exact Rational 1/5-Approximate Kite-Equilibrium Regret Bounds.
-/

namespace ApproxNashCore

/-! ## Section 1: Exact-Integer Sums and Convex Combinations over Fin n -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-! ## Section 2: Universal DMP 1/2-Approximate Nash Equilibrium Theorem -/

/-! ## Section 3: Universal 1/5-Approximate Kite-Equilibrium Regret Bound -/

end ApproxNashCore


