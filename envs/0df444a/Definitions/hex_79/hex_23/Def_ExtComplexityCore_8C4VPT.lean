-- Prove2me | Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT
-- name    : ExtComplexityCore_8C4VPT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T02:37:36.326678+00:00
-- url     : https://prove2.me/theorems/79238517-c66d-55ed-8ca6-60358ddec51e
-- title:
--   Core Lean 4 Definitions for Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products** (`ARR-2026-0WKHQBJJDA8C4VPT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ExtComplexityCore.lean` ([AIRR.SCIENCE record `ARR-2026-0WKHQBJJDA8C4VPT`](https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean (definitions)

/-
  ARR-2026-0WKHQBJJDA8C4VPT v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Nonnegative Matrix Factorization Positivity & Submatrix Heredity,
  Cartesian-Product Slack-Matrix Subadditivity (xc(P x Q) <= xc(P) + xc(Q)),
  Fooling-Set Nonnegative Rank Lower Bound, and Strict Non-Additivity Certification.
-/

namespace ExtComplexityCore

/-! ## Section 1: Exact Nonnegative Matrix Factorizations over Arbitrary Dimensions -/

def sumFin : {r : Nat} → (Fin r → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun k => f k.castSucc) + f (Fin.last _)

/-- A rank-r exact integer nonnegative factorization of matrix S : I -> J -> Int. -/
def HasNonnegFact {I J : Type} (S : I → J → Int) (r : Nat) : Prop :=
  ∃ (U : I → Fin r → Int) (V : Fin r → J → Int),
    (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧
    (∀ i j, S i j = sumFin (fun k => U i k * V k j))

/-! ## Section 2: Universal Cartesian-Product Subadditivity xc(P x Q) <= xc(P) + xc(Q) -/

/-- Block-diagonal slack matrix of Cartesian product P1 x P2:
    facets are I1 + I2, vertices are J1 x J2;
    slack of facet inl i1 at vertex (j1, j2) is S1 i1 j1;
    slack of facet inr i2 at vertex (j1, j2) is S2 i2 j2. -/
def prodSlack {I1 J1 I2 J2 : Type}
    (S1 : I1 → J1 → Int) (S2 : I2 → J2 → Int) : (I1 ⊕ I2) → (J1 × J2) → Int
  | Sum.inl i1, (j1, _) => S1 i1 j1
  | Sum.inr i2, (_, j2) => S2 i2 j2

/-! ## Section 3: Universal Fooling-Set Lower Bound on Nonnegative Rank -/

end ExtComplexityCore


