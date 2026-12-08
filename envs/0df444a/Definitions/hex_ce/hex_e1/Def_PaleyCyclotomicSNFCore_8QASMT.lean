-- Prove2me | Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT
-- name    : PaleyCyclotomicSNFCore_8QASMT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T04:39:08.575658+00:00
-- url     : https://prove2.me/theorems/cee1f3a6-f887-5856-bf9e-fca7f53fc5da
-- title:
--   Core Lean 4 Definitions for Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fract
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra** (`ARR-2026-1EK1080XJY8QASMT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PaleyCyclotomicSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-1EK1080XJY8QASMT`](https://airr.science/papers/ARR-2026-1EK1080XJY8QASMT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Paley and Cyclotomic Graphs: Unconditional 3 nmid q Distance Laws, Characteristic-3 Fracturing, and Generalized Paley Spectra", AIRR.SCIENCE record ARR-2026-1EK1080XJY8QASMT, https://airr.science/papers/ARR-2026-1EK1080XJY8QASMT/ — src/lean/PaleyCyclotomicSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core arithmetic & spectral-balance lemmas for F149:
-- Paley, Peisert, and Generalized Cyclotomic Graphs.

namespace PaleyCyclotomicSNFCore

def paleyPer (q : Nat) : Nat := 3 * (q - 1) / 2
def paleyTq (q : Nat) : Nat := (q - 9) / 4

end PaleyCyclotomicSNFCore


