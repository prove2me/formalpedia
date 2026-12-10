-- Prove2me | Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
-- name    : BinaryTrinomialsCert_8PBBTY
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T18:08:11.802894+00:00
-- url     : https://prove2.me/theorems/479123d4-8354-554d-b6c5-8234c7fdbb96
-- title:
--   Core Lean 4 Definitions for Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials** (`ARR-2026-19HWH5MKYH8PBBTY`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/BinaryTrinomialsCert.lean` ([AIRR.SCIENCE record `ARR-2026-19HWH5MKYH8PBBTY`](https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Modular Obstruction Sieves, Direct F_2[X] Kernel-Orbit Factorizations, and Certified Power-Substitution Towers for Binary Irreducible Trinomials", AIRR.SCIENCE record ARR-2026-19HWH5MKYH8PBBTY, https://airr.science/papers/ARR-2026-19HWH5MKYH8PBBTY/ (DOI: 10.5281/zenodo.24642840) — src/lean/BinaryTrinomialsCert.lean (definitions)

/-
Constructive Lean 4.36.0 Formalization (0 sorry, 0 grind, 0 Classical.choice)
Binary Irreducible Trinomials T_k(X) = X^{(4^k+2)/3} + X + 1, Modular Obstruction
Sieves, Cubic/Quadratic Reciprocity Reduction, and Power-Substitution Towers
(extending Fu, Li, and Zuo, arXiv:2611.34282v1).
-/

namespace BinaryTrinomials

/-- Exact integer power 4^k without external imports. -/
def pow4 : Nat → Nat
  | 0 => 1
  | k + 1 => 4 * pow4 k

/-- Auxiliary exact integer power a^n. -/
def npow (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => a * npow a n

/-- Modulus M_k = 4^k + 3. -/
def M_mod (k : Nat) : Nat := pow4 k + 3

/-- Degree m_k = (4^k + 2) / 3. -/
def m_deg (k : Nat) : Nat := (pow4 k + 2) / 3

end BinaryTrinomials


