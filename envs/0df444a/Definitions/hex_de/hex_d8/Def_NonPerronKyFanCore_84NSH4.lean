-- Prove2me | Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4
-- name    : NonPerronKyFanCore_84NSH4
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T03:33:18.044215+00:00
-- url     : https://prove2.me/theorems/ded8d852-2c9a-5805-8f74-50d739021833
-- title:
--   Core Lean 4 Definitions for Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-He
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation** (`ARR-2026-0JMFAFR2MM84NSH4`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/NonPerronKyFanCore.lean` ([AIRR.SCIENCE record `ARR-2026-0JMFAFR2MM84NSH4`](https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean (definitions)

/-!
# NonPerronKyFanCore.lean — Standalone Mathlib-Free Constructive Core for AIRR Frontier F55
Paper: ARR-2026-0JMFAFR2MM84NSH4
Title: "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity,
        Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation"

Strictly constructive Lean 4.36.0 core:
  - Zero Mathlib imports
  - Zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`
  - Every algebraic theorem is unconditionally valid (zero vacuous hypotheses!)
  - Genuine strong-induction proof of irrationality of sqrt(5) over Z (certifying k=4 Galois uniqueness)
-/

namespace NonPerronKyFan

/-! ### 1. Exact Quartic Majorant and Isotropic 2-Design Tensor Norms -/

/-! ### 2. Galois Irrationality of sqrt(5) over Z (Certifying k = 4 Uniqueness & k = 3 Strictness) -/

/-! ### 3. Universal All-k Mohar Improvement & Nordhaus-Gaddum Algebraic Cores -/

/-! ### 4. Zero-Division Higher-k List Bessel Orthogonality Bound -/

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def dotList : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

def residualSqList (k S0 V1 : Int) : List Int → List Int → Int
  | c :: cs, f :: fs =>
      let r := k - S0 * c - k * V1 * f
      r * r + residualSqList k S0 V1 cs fs
  | _, _ => 0

/-! ### 5. Zero-Axiom Separation & Quantum Gap Certificates (k = 2, 3, 4, 7, 8, 24) -/

end NonPerronKyFan


