-- Prove2me | Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A
-- name    : MatrixFormsSNFCore_9SD89A
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T07:22:10.758965+00:00
-- url     : https://prove2.me/theorems/d26cf027-8e35-5781-8f0a-3539020ecba8
-- title:
--   Core Lean 4 Definitions for Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternati
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra** (`ARR-2026-6TBM5GV6589SD89A`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MatrixFormsSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-6TBM5GV6589SD89A`](https://airr.science/papers/ARR-2026-6TBM5GV6589SD89A/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra", AIRR.SCIENCE record ARR-2026-6TBM5GV6589SD89A, https://airr.science/papers/ARR-2026-6TBM5GV6589SD89A/ â€” src/lean/MatrixFormsSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core arithmetic & spectral-balance identities for F147:
-- Bilinear, Hermitian, Alternating, and Symmetric Matrix-Forms Graphs over F_q.

namespace MatrixFormsSNFCore

def bilOrder (q e : Nat) : Nat := (q * q) ^ e
def bilDeg (q e : Nat) : Nat := (q + 1) * (q ^ e - 1)
def bilMultR (q e : Nat) : Nat := (q + 1) * (q ^ e - 1)

end MatrixFormsSNFCore


