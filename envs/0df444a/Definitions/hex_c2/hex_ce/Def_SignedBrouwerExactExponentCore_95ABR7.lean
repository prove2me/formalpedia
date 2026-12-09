-- Prove2me | Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7
-- name    : SignedBrouwerExactExponentCore_95ABR7
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T04:35:49.861817+00:00
-- url     : https://prove2.me/theorems/c2ce90c1-1108-5128-9def-fdd29f9756da
-- title:
--   Core Lean 4 Definitions for The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions** (`ARR-2026-3HT44ESVZY95ABR7`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SignedBrouwerExactExponentCore.lean` ([AIRR.SCIENCE record `ARR-2026-3HT44ESVZY95ABR7`](https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions", AIRR.SCIENCE record ARR-2026-3HT44ESVZY95ABR7, https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/ (DOI: 10.5281/zenodo.24731498) â€” src/lean/SignedBrouwerExactExponentCore.lean (definitions)

/-
  SignedBrouwerExactExponentCore.lean — Standalone Mathlib-free Lean 4.36.0
  auxiliary arithmetic and algebraic core for ARR-2026-3HT44ESVZY95ABR7.

  Mechanizes (strictly constructive, 0 Classical.choice, 0 sorryAx):
  1. Layer-Cake Chebyshev product identity and cleared-denominator AM-GM /
     Young 4th-power inequalities for the universal k^(4/3) Signed Brouwer
     upper bound (Theorem 1.1) and the sharp signed-complete constant
     3 / 2^(7/3) (Theorem 1.2).
  2. Exact integer parameter identities, trace/squared-trace balance, and
     closed-form Signed Brouwer excess formula for Taylor's unitary regular
     two-graphs (n = q^3 + 1, r = q^2 - q + 1, k = q(q^2 - q + 1),
     excess = q(q - 1)(q^2 - q + 1) / 2) and their Cauchy vertex-deleted
     induced subgraphs (Theorem 1.3).
  3. Zero-axiom rfl kernel certificates for Taylor two-graphs at q = 3, 5, 7,
     9, 11, for the universal non-asymptotic constant 8^3 > 3^3 * 7^4 / 128,
     and for Nagura's [x, 6x/5] prime-gap positive lower constant
     (6/5 - (6/5)^4 / 2 = 102/625 > 4/25).
-/

namespace SignedBrouwerCore

/-- Zero-axiom rfl certificates for concrete Taylor unitary regular two-graphs
    at q = 3, 5, 7, 9, 11 (exact integer excesses 21, 210, 903, 2628, 6105). -/
def taylorCheck (q n r k exc : Nat) : Bool :=
  (n == q * q * q + 1) &&
  (r == q * q - q + 1) &&
  (k == q * r) &&
  (2 * (k * (n - 1 + q)) == n * (n - 1) + k * (k + 1) + 2 * exc)

end SignedBrouwerCore


