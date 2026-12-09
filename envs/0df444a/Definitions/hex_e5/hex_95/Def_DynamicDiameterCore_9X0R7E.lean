-- Prove2me | Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E
-- name    : DynamicDiameterCore_9X0R7E
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T01:36:51.078421+00:00
-- url     : https://prove2.me/theorems/e59517e0-7862-5fe5-a8a0-52301923608d
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynami
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams** (`ARR-2026-2ARNEBQZT19X0R7E`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/DynamicDiameterCore.lean` ([AIRR.SCIENCE record `ARR-2026-2ARNEBQZT19X0R7E`](https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams", AIRR.SCIENCE record ARR-2026-2ARNEBQZT19X0R7E, https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/ (DOI: 10.5281/zenodo.24645657) â€” lean/DynamicDiameterCore.lean (definitions)

/-
  ARR-2026-2ARNEBQZT19X0R7E v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Arbitrary-Anchor Factor-2 Metric Diameter Approximation,
  Arbitrary-Dimension Euclidean Parallelogram Law, Exact Variance-Hull Decomposition,
  and Exact sqrt(3) < 2 Squared Threshold Separation.
-/

namespace DynamicDiameterCore

/-! ## Section 1: Universal Factor-2 Metric Diameter Bound from Any Anchor -/

/-! ## Section 2: Universal Arbitrary-Dimension Parallelogram Law & Variance-Hull Identity -/

def sumFin : {d : Nat} → (Fin d → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def normSq {d : Nat} (u : Fin d → Int) : Int :=
  sumFin (fun i => u i * u i)

end DynamicDiameterCore


