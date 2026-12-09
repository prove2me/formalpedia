-- Prove2me | Definitions.hex_0b.hex_0d.Def_AlmostLinearSSSPCore_8M7SSF
-- name    : AlmostLinearSSSPCore_8M7SSF
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T23:43:52.82148+00:00
-- url     : https://prove2.me/theorems/0b0dd20b-bbc8-50de-9493-7558ab220572
-- title:
--   Core Lean 4 Definitions for Exact Radial Excursion Thresholds, p-Band Tower Conservation, the Unconditional Las Vegas Omega(N log log log N) Octave-
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Radial Excursion Thresholds, p-Band Tower Conservation, the Unconditional Las Vegas Omega(N log log log N) Octave-Decision Barrier, and 172-Order-of-Magnitude Outer Threshold Sharpening for Almost-Linear Single-Source Shortest Paths** (`ARR-2026-2HWVP4TQTZ8M7SSF`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/AlmostLinearSSSPCore.lean` ([AIRR.SCIENCE record `ARR-2026-2HWVP4TQTZ8M7SSF`](https://airr.science/papers/ARR-2026-2HWVP4TQTZ8M7SSF/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Radial Excursion Thresholds, p-Band Tower Conservation, the Unconditional Las Vegas Omega(N log log log N) Octave-Decision Barrier, and 172-Order-of-Magni", AIRR.SCIENCE record ARR-2026-2HWVP4TQTZ8M7SSF, https://airr.science/papers/ARR-2026-2HWVP4TQTZ8M7SSF/ (DOI: 10.5281/zenodo.24648857) â€” lean/AlmostLinearSSSPCore.lean (definitions)

/-
  ARR-2026-2HWVP4TQTZ8M7SSF v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Shortest-Path Edge Relaxation Invariant, Nonnegative Walk Monotonicity,
  Optimal Substructure Decomposition, and Exact p-Band Partition Conservation.
-/

namespace AlmostLinearSSSPCore

/-! ## Section 1: Universal Shortest-Path Edge Relaxation Soundness & Monotonicity -/

/-- Exact integer minimum. -/
def imin (a b : Int) : Int := if a ≤ b then a else b

/-! ## Section 2: Universal Nonnegative-Weight Walk Monotonicity & Optimal Substructure -/

/-- Weighted directed walk over arbitrary vertex type V with integer edge weights. -/
inductive WWalk {V : Type} (W : V → V → Int → Prop) : V → V → Int → Prop
  | nil (u : V) : WWalk W u u 0
  | cons {u v t : V} {w acc : Int} (he : W u v w) (rest : WWalk W v t acc) :
      WWalk W u t (w + acc)

/-! ## Section 3: Universal p-Band Radial Partition Conservation -/

def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

end AlmostLinearSSSPCore


