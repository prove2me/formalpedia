-- Prove2me | Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6
-- name    : BesselWronskianParity_9X38F6
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T16:54:19.481435+00:00
-- url     : https://prove2.me/theorems/8e85bcc2-12cc-5b01-a45a-c2b1c5fc5e2c
-- title:
--   Core Lean 4 Definitions for Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicit
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity** (`ARR-2026-3FHSR0Q6W49X38F6`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/BesselWronskianParity.lean` ([AIRR.SCIENCE record `ARR-2026-3FHSR0Q6W49X38F6`](https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to Kernel-and-Anchor Proofs of Global Ratio Monotonicity", AIRR.SCIENCE record ARR-2026-3FHSR0Q6W49X38F6, https://airr.science/papers/ARR-2026-3FHSR0Q6W49X38F6/ â€” lean/BesselWronskianParity.lean (definitions)

/-
  BesselWronskianParity.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of the exact algebraic,
  combinatorial, recurrence-inequality, and perturbation-admissibility
  certificates for:
    "Endpoint Parity Loss in a Bessel Wronskian: an Exact Obstruction to
     Kernel-and-Anchor Proofs of Global Ratio Monotonicity" (v2)
    AIRR Record: ARR-2026-3FHSR0Q6W49X38F6
    Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT
-/

namespace BesselWronskianParity

/-! ## 1. Exact Wronskian antisymmetrization and small-coupling anchor -/

/-! ## 2. Exact endpoint edgewise cancellation and cubic coefficient c_3 -/

/-- Alternating sign helper (-1)^(k+1) on Nat. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then -1 else 1

/-- Finite sum from m = 1 to N: sum_{m=1}^{N} f(m). -/
def sumOneTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumOneTo f n + f (n + 1)

/-! ## 3. Exact algebraic core of the pointwise-positive c_3 integral -/

/-! ## 4. Global strict ratio ordering r_{m+1}(beta) - r_m(beta) > 2(2m+1)/beta^2 -/

/-! ## 5. Envelope domination and exact cancellation exponent bounds -/

/-! ## 6. Two-mode perturbation, admissibility radius, and flat-at-0 bump -/

end BesselWronskianParity


