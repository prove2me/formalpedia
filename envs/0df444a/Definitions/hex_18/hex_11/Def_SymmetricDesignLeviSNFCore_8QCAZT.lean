-- Prove2me | Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT
-- name    : SymmetricDesignLeviSNFCore_8QCAZT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T07:43:53.914405+00:00
-- url     : https://prove2.me/theorems/18110e86-fceb-52a4-8246-d418989fecf7
-- title:
--   Core Lean 4 Definitions for Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Dista
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical Groups, and Biplane Separation** (`ARR-2026-5Y98B8VHFF8QCAZT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SymmetricDesignLeviSNFCore.lean` ([AIRR.SCIENCE record `ARR-2026-5Y98B8VHFF8QCAZT`](https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Symmetric (v,k,lambda) Design Levi Graphs: Universal Characteristic-2 Distance Collapse, Projective-Plane Critical ", AIRR.SCIENCE record ARR-2026-5Y98B8VHFF8QCAZT, https://airr.science/papers/ARR-2026-5Y98B8VHFF8QCAZT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean (definitions)

-- Mathlib-free Lean 4.36.0 core algebraic & design-identity lemmas for F154:
-- Symmetric (v, k, lambda) Design Levi Graphs across (A, L, Q, D).

namespace SymmetricDesignLeviSNFCore

def pgOrder (q : Nat) : Nat := q * q + q + 1
def pgDeg (q : Nat) : Nat := q + 1
def pgHamadaPrime (p : Nat) : Nat := (p + 1) * p / 2 + 1

end SymmetricDesignLeviSNFCore


