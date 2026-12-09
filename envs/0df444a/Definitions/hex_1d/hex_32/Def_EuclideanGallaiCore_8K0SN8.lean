-- Prove2me | Definitions.hex_1d.hex_32.Def_EuclideanGallaiCore_8K0SN8
-- name    : EuclideanGallaiCore_8K0SN8
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T02:26:34.548939+00:00
-- url     : https://prove2.me/theorems/1d32d07a-eca2-5211-b80e-072a860547c5
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical Euclidean Gallai Theorem** (`ARR-2026-2A7A1Z3VY68K0SN8`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/EuclideanGallaiCore.lean` ([AIRR.SCIENCE record `ARR-2026-2A7A1Z3VY68K0SN8`](https://airr.science/papers/ARR-2026-2A7A1Z3VY68K0SN8/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Similarity, Subspace-Equivalence, and Rainbow Union-Bound Certificates for the Canonical Euclidean Gallai Theorem", AIRR.SCIENCE record ARR-2026-2A7A1Z3VY68K0SN8, https://airr.science/papers/ARR-2026-2A7A1Z3VY68K0SN8/ (DOI: 10.5281/zenodo.24646471) â€” lean/EuclideanGallaiCore.lean (definitions)

/-
  ARR-2026-2A7A1Z3VY68K0SN8 v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Arbitrary-Dimension Euclidean Similarity Scaling & Translation Invariance,
  2D Rotation-Scaling Exact Distance Law, Subspace Congruence Equivalence,
  and Monochromatic-vs-Rainbow Colouring Dichotomy.
-/

namespace EuclideanGallaiCore

/-! ## Section 1: Arbitrary-Dimension Squared Euclidean Distance & Similarity Laws -/

def sumFin : {d : Nat} → (Fin d → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def distSq {d : Nat} (x y : Fin d → Int) : Int :=
  sumFin (fun i => (x i - y i) * (x i - y i))

/-! ## Section 2: Subspace Congruence Equivalence & Canonical Colouring Dichotomy -/

end EuclideanGallaiCore


