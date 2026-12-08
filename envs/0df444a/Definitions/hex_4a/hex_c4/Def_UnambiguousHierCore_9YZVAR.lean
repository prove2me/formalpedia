-- Prove2me | Definitions.hex_4a.hex_c4.Def_UnambiguousHierCore_9YZVAR
-- name    : UnambiguousHierCore_9YZVAR
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T08:03:33.108617+00:00
-- url     : https://prove2.me/theorems/4ac4be98-87ed-5453-9aa3-98502008c51a
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact Combinatorial Certificates for Input-Oblivious Unambiguous Hierarchies, Krentel Lex-Max OGTD Colla
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact Combinatorial Certificates for Input-Oblivious Unambiguous Hierarchies, Krentel Lex-Max OGTD Collapse, and Single-Query Promise Elimination** (`ARR-2026-68VR3XCP679YZVAR`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/UnambiguousHierCore.lean` ([AIRR.SCIENCE record `ARR-2026-68VR3XCP679YZVAR`](https://airr.science/papers/ARR-2026-68VR3XCP679YZVAR/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact Combinatorial Certificates for Input-Oblivious Unambiguous Hierarchies, Krentel Lex-Max OGTD Collapse, and Single-Query Promise Eliminatio", AIRR.SCIENCE record ARR-2026-68VR3XCP679YZVAR, https://airr.science/papers/ARR-2026-68VR3XCP679YZVAR/ (DOI: 10.5281/zenodo.24646501) â€” lean/UnambiguousHierCore.lean (definitions)

/-
  ARR-2026-68VR3XCP679YZVAR v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Unambiguous-Witness Composition, Lexicographic Binary-Search Interval Collapse,
  Single-Query Promise Elimination, and Tally-Encoding Injectivity.
-/

namespace UnambiguousHierCore

/-! ## Section 1: Universal Unambiguous-Witness Predicate Closure -/

/-- A witness predicate P : X -> W -> Prop is unambiguous iff every x has at most one witness. -/
def IsUnambiguous {X W : Type} (P : X → W → Prop) : Prop :=
  ∀ x w1 w2, P x w1 → P x w2 → w1 = w2

/-! ## Section 2: Universal Krentel Lex-Max Prefix Binary-Search Collapse -/

/-! ## Section 3: Universal Single-Query Promise Elimination -/

/-! ## Section 4: Universal Tally-Set Unary Encoding Injectivity -/

/-- Unary tally string 1^n represented as List Bool. -/
def tallyWord : Nat → List Bool
  | 0 => []
  | n + 1 => true :: tallyWord n

end UnambiguousHierCore


