-- Prove2me | Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990
-- name    : PolyakovPhaseCerts_8RE990
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T00:00:10.378828+00:00
-- url     : https://prove2.me/theorems/0e4e49b7-5369-5776-b6d1-3ee4511293a3
-- title:
--   Core Lean 4 Definitions for Exact Effective Polyakov-Loop Reduction, Dobrushin Screening Mass Gaps, and Dual-Reflection Peierls Deconfinement Phase
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Effective Polyakov-Loop Reduction, Dobrushin Screening Mass Gaps, and Dual-Reflection Peierls Deconfinement Phase Transitions in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-5VB0J0CEGG8RE990`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PolyakovPhaseCerts.lean` ([AIRR.SCIENCE record `ARR-2026-5VB0J0CEGG8RE990`](https://airr.science/papers/ARR-2026-5VB0J0CEGG8RE990/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Effective Polyakov-Loop Reduction, Dobrushin Screening Mass Gaps, and Dual-Reflection Peierls Deconfinement Phase Transitions in d-Dimensional SU(N) Latti", AIRR.SCIENCE record ARR-2026-5VB0J0CEGG8RE990, https://airr.science/papers/ARR-2026-5VB0J0CEGG8RE990/ (DOI: 10.5281/zenodo.24645238) — src/lean/PolyakovPhaseCerts.lean (definitions)

/-!
Standalone Zero-Import Lean 4.36.0 Proof Kernel for Paper YM-5 (ARR-2026-5VB0J0CEGG8RE990):
  Exact Effective Polyakov-Loop Reduction, Dobrushin Screening Mass Gaps, and
  Dual-Reflection Peierls Deconfinement Phase Transitions in d-Dimensional SU(N)
  Lattice Yang-Mills Theory.

Compiles with: lean -DwarningAsError=true src/lean/PolyakovPhaseCerts.lean
Dependencies: ZERO imports, ZERO sorry, ZERO Classical.choice.
-/

namespace YMPolyakovPhase

/-! ## Section 1: Exact Algebraic & Combinatorial Lemmas (Theorems 3.1, 4.1, 5.1) -/

/-- Direct recursion for the exact quadratic sum over symmetric lattice points
    `S(k) = sum_{r=0}^{k-1} (k - 1 - 2r)^2` via adding the two endpoints `±k` at step `k -> k+2`. -/
def symSqRec : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => symSqRec k + 2 * (k + 1) * (k + 1)

/-! ## Section 2: Exact Integer Verification of All 14 Low-T Confinement Certificates -/

def exp16Num (sig1e4 : Nat) : Nat :=
  let D := 160000
  240 * D^5 + 240 * sig1e4 * D^4 + 120 * sig1e4^2 * D^3 + 40 * sig1e4^3 * D^2 + 10 * sig1e4^4 * D + 3 * sig1e4^5

def exp16Den : Nat := 240 * 160000^5

def confCertValid (D h_hi sig1e4 : Nat) : Bool :=
  let S := 1000000
  let dob := 2 * D * h_hi
  (dob < S) && (sig1e4 > 0) && (sig1e4 <= 50000) &&
  (dob * (exp16Num sig1e4)^16 <= S * exp16Den^16)

/-! ## Section 3: Exact Integer Verification of All 8 High-T Deconfinement Certificates -/

def deconfCertValid (D r_cont_hi p_site_hi p_opp_hi lro_poly_lo : Nat) : Bool :=
  let S := 1000000
  let cos2_lo := 205740
  let p_diff := 2 * p_opp_hi + 2 * p_site_hi
  let u := S - r_cont_hi
  (r_cont_hi < S) &&
  (r_cont_hi * (2 * D + 1) <= 2 * D * S) &&
  (r_cont_hi^(2 * D) * ((2 * D - 2) * S * u + r_cont_hi * S) <=
    p_opp_hi * (D - 1) * (3 * D - 4) * u * u * S^(2 * D - 1)) &&
  (2 * p_diff < S) &&
  (lro_poly_lo > 0) &&
  (cos2_lo * (S - p_diff) > S * p_diff) &&
  (4 * (cos2_lo * (S - p_diff) - S * p_diff) >= lro_poly_lo * (S * 100))

/-! ## Section 4: Axiom Audit (0 sorry, 0 Classical.choice) -/

end YMPolyakovPhase


