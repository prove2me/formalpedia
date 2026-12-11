-- Prove2me | Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ
-- name    : CrissCrossDeletionCert_82PBTJ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T04:25:41.146779+00:00
-- url     : https://prove2.me/theorems/db9edefd-9789-5a38-9271-41d79cc8cdb6
-- title:
--   Core Lean 4 Definitions for Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication** (`ARR-2026-23YD479AX282PBTJ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CrissCrossDeletionCert.lean` ([AIRR.SCIENCE record `ARR-2026-23YD479AX282PBTJ`](https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes via Deleted-Slice Run-Tiering and Exact Indel-Pair Deduplication", AIRR.SCIENCE record ARR-2026-23YD479AX282PBTJ, https://airr.science/papers/ARR-2026-23YD479AX282PBTJ/ (DOI: 10.5281/zenodo.24641992) — src/lean/CrissCrossDeletionCert.lean (definitions)

/-
Deep Constructive Lean 4.36.0 Formalization (0 sorry, 0 grind, 0 Classical.choice)
Sharp Non-Asymptotic Sphere-Packing Bounds for (1,1)-Criss-Cross Deletion Codes
via Run-Tiered Bad-Array Packing and Exact Levenshtein Indel-Pair Deduplication
(strictly advancing Li, Sun, and Ge, arXiv:2611.34447v1).
-/

namespace CrissCrossDeletion

/-- Exact integer power a^k. -/
def npow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => a * npow a k

/-- Number of maximal constant runs in a finite sequence over Nat. -/
def runs : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a = b then 0 else 1) + runs (b :: rest)

/-- Delete the element at index k (0-indexed) from a list. -/
def deleteAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: deleteAt k xs

end CrissCrossDeletion


