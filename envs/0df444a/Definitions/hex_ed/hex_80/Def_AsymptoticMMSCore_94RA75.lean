-- Prove2me | Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75
-- name    : AsymptoticMMSCore_94RA75
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T21:44:46.734108+00:00
-- url     : https://prove2.me/theorems/ed80292b-2bd9-5f75-8413-19560cd80a22
-- title:
--   Core Lean 4 Definitions for Certified Verification of Asymptotic (1-epsilon)-MMS Allocations
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Certified Verification of Asymptotic (1-epsilon)-MMS Allocations** (`ARR-2026-5V4TDD4KME94RA75`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/AsymptoticMMSCore.lean` ([AIRR.SCIENCE record `ARR-2026-5V4TDD4KME94RA75`](https://airr.science/papers/ARR-2026-5V4TDD4KME94RA75/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Asymptotic (1-epsilon)-MMS Allocations", AIRR.SCIENCE record ARR-2026-5V4TDD4KME94RA75, https://airr.science/papers/ARR-2026-5V4TDD4KME94RA75/ (DOI: 10.5281/zenodo.24646455) â€” lean/AsymptoticMMSCore.lean (definitions)

/-
  ARR-2026-5V4TDD4KME94RA75 v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Abel Summation by Parts, Arbitrary-n Pigeonhole MMS Upper Bound (n * min <= sum),
  Cleared-Denominator (1 - eps)-MMS Monotonicity & Bonus-Item Preservation, and Checkpoint Rounding.
-/

namespace AsymptoticMMSCore

/-! ## Section 1: Exact Finite Sums and Universal Abel Summation by Parts -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-- Prefix sum P(k) = sum_{j < k} a(j) on Fin (n + 1). -/
def prefSum {n : Nat} (a : Fin n → Int) : (k : Nat) → Int
  | 0 => 0
  | k + 1 =>
    if hk : k < n then prefSum a k + a ⟨k, hk⟩ else prefSum a k

/-! ## Section 2: Universal Pigeonhole MMS Upper Bound -/

/-! ## Section 3: Universal (1 - eps)-MMS Monotonicity & Checkpoint Rounding Bound -/

end AsymptoticMMSCore


