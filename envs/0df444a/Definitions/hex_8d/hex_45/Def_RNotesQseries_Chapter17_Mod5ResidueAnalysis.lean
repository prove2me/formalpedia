-- Prove2me | Definitions.hex_8d.hex_45.Def_RNotesQseries_Chapter17_Mod5ResidueAnalysis
-- name    : RNotesQseries_Chapter17_Mod5ResidueAnalysis
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:56:05.073288+00:00
-- url     : https://prove2.me/theorems/8d45373a-21b9-5eaa-839d-6d91d287374a
-- title:
--   q-series library module Chapter17_Mod5ResidueAnalysis (rnote support copy)
-- statement:
--   Support module `Chapter17_Mod5ResidueAnalysis` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 0 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter17_Mod5ResidueAnalysis of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Mathlib.Data.ZMod.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Ramanujan-Watson mod-5 residue analysis

Key combinatorial facts at the heart of Ramanujan's 1919 proof of
`∀ n, 5 ∣ p(5n+4)`.  Working in `ZMod 5` (where 2 is invertible with
inverse 3), the triangular and pentagonal exponents become:

  - **Triangular** `T_k = k(k+1)/2`; in ZMod 5: `3·k·(k+1)`.
    Range: `{0, 1, 3} ⊂ ZMod 5`.
  - **Pentagonal** `P_j = j(3j+1)/2`; in ZMod 5: `3·j·(3j+1)`.
    Range: `{0, 1, 2} ⊂ ZMod 5`.

The Jacobi coefficient `2k+1` vanishes in ZMod 5 exactly when `k ≡ 2`,
which is exactly when `T_k ≡ 3` (mod 5).  So contributing pairs have
`T_k ∈ {0, 1}` and `P_j ∈ {0, 1, 2}`, giving `T_k + P_j ∈ {0,1,2,3}` —
**never 4**.

This file proves the enumeration facts by `decide` on `Fin 5` / `ZMod 5`.
-/

namespace RNotesQseries
namespace PartIV
namespace Ch17

open ZMod















end Ch17
end PartIV
end RNotesQseries


