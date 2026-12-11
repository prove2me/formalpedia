-- Prove2me | Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P
-- name    : FunctionalBatchCodesCert_82GB9P
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T12:11:46.080895+00:00
-- url     : https://prove2.me/theorems/2344b30f-d217-5a6c-89d0-2c6156853638
-- title:
--   Core Lean 4 Definitions for Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polyn
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery** (`ARR-2026-1QB4NWGYYC82GB9P`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/FunctionalBatchCodesCert.lean` ([AIRR.SCIENCE record `ARR-2026-1QB4NWGYYC82GB9P`](https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean (definitions)

/-
Deep Constructive Lean 4.36.0 Formalization (0 sorry, 0 grind, 0 custom axioms)
Characteristic-2 Two-Layer Functional Batch Theorems, Even-q Balanced-Flag &
Hyperplane-Concentrated Batch Codes, Polynomial-Time Recovery Identities, and
Sharp Projective-Simplex Capacities (strictly advancing Essayag & Zabokritskiy, arXiv:2611.34382v1).
-/

namespace FunctionalBatchCodes

/-- Explicit constructive finite field F_4 = {0, 1, w, w+1} encoded as Fin 4. -/
def f4Add (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 1
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 2
  | _, _ => 3

def f4Mul (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ | _, 0 => 0
  | 1, x | x, 1 => ⟨x % 4, Nat.mod_lt _ (by decide)⟩
  | 2, 2 => 3
  | 2, 3 | 3, 2 => 1
  | _, _ => 2

def f4Inv (a : Fin 4) : Fin 4 :=
  match a.val with
  | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2

/-- Geometric projective-point count N_s(q) = 1 + q + ... + q^(s-1) = (q^s - 1)/(q - 1). -/
def projCount (q : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => q * projCount q s + 1

def powQ (q : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => q * powQ q s

end FunctionalBatchCodes


