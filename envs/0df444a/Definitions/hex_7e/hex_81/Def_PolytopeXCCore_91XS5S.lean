-- Prove2me | Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S
-- name    : PolytopeXCCore_91XS5S
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T14:29:49.223477+00:00
-- url     : https://prove2.me/theorems/7e8118d5-74f7-582b-ad81-aa2027c23a82
-- title:
--   Core Lean 4 Definitions for Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products** (`ARR-2026-6F2FCZYGK691XS5S`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/PolytopeXCCore.lean` ([AIRR.SCIENCE record `ARR-2026-6F2FCZYGK691XS5S`](https://airr.science/papers/ARR-2026-6F2FCZYGK691XS5S/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-6F2FCZYGK691XS5S, https://airr.science/papers/ARR-2026-6F2FCZYGK691XS5S/ (DOI: 10.5281/zenodo.24644613) â€” lean/PolytopeXCCore.lean (definitions)

/-
  ARR-2026-6F2FCZYGK691XS5S v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Standard d-Simplex Slack-Matrix Factorization Upper Bound, Nonnegative
  Factorization Additive Subadditivity, and One-Way Nonnegative Diagonal Scaling Closure over Int.
-/

namespace PolytopeXCCore

/-! ## Section 1: Exact Finite Sums and Nonnegative Factorizations -/

def sumFin : {r : Nat} → (Fin r → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun k => f k.castSucc) + f (Fin.last _)

def HasNonnegFact {I J : Type} (S : I → J → Int) (r : Nat) : Prop :=
  ∃ (U : I → Fin r → Int) (V : Fin r → J → Int),
    (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧
    (∀ i j, S i j = sumFin (fun k => U i k * V k j))

/-! ## Section 2: Universal Standard d-Simplex Slack Matrix Identity -/

/-- Exact Kronecker delta slack matrix of the standard d-simplex on Fin (d + 1) x Fin (d + 1). -/
def simplexSlack (d : Nat) (i j : Fin (d + 1)) : Int :=
  if i = j then 1 else 0

/-! ## Section 3: Universal Additive Subadditivity & Positive Diagonal Scaling Invariance -/

end PolytopeXCCore


