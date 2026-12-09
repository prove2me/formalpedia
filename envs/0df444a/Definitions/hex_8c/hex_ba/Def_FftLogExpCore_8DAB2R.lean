-- Prove2me | Definitions.hex_8c.hex_ba.Def_FftLogExpCore_8DAB2R
-- name    : FftLogExpCore_8DAB2R
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T22:53:30.594498+00:00
-- url     : https://prove2.me/theorems/8cba7bb2-6ba3-5233-a2bc-1704de5a6a5e
-- title:
--   Core Lean 4 Definitions for Constructive Algebraic and Spectral-Repair Certificates for the 1/2 Logarithmic Exponent of Finite Fourier Transforms
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Algebraic and Spectral-Repair Certificates for the 1/2 Logarithmic Exponent of Finite Fourier Transforms** (`ARR-2026-1BXNNHNTEA8DAB2R`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/FftLogExpCore.lean` ([AIRR.SCIENCE record `ARR-2026-1BXNNHNTEA8DAB2R`](https://airr.science/papers/ARR-2026-1BXNNHNTEA8DAB2R/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Algebraic and Spectral-Repair Certificates for the 1/2 Logarithmic Exponent of Finite Fourier Transforms", AIRR.SCIENCE record ARR-2026-1BXNNHNTEA8DAB2R, https://airr.science/papers/ARR-2026-1BXNNHNTEA8DAB2R/ (DOI: 10.5281/zenodo.24648113) â€” lean/FftLogExpCore.lean (definitions)

/-
  ARR-2026-1BXNNHNTEA8DAB2R v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Two-Phase Controlled-Addition Swap Order-4 Law,
  2x2 Clifford/Potter Matrix Linearization L^2 = (a^2 + b*c)*I,
  Bluestein Chirp Index Identity, and Arbitrary-Dimension Hamming Metric.
-/

namespace FftLogExpCore

/-! ## Section 1: Controlled-Addition Swap & Clifford/Potter Linearization -/

/-- Three-shear controlled-addition swap step (x, y) -> (y, -x). -/
def shearSwap (x y : Int) : Int × Int :=
  let x1 := x + y
  let y1 := y - x1
  let x2 := x1 + y1
  (x2, y1)

/-! ## Section 2: Universal Arbitrary-Dimension Hamming Distance Metric -/

def sumFin : {d : Nat} → (Fin d → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def hamming {d : Nat} (x y : Fin d → Bool) : Nat :=
  sumFin (fun i => if x i = y i then 0 else 1)

end FftLogExpCore


