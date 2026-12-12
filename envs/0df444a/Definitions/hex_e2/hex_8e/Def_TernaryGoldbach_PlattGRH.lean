-- Prove2me | Definitions.hex_e2.hex_8e.Def_TernaryGoldbach_PlattGRH
-- name    : TernaryGoldbach_PlattGRH
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T03:15:17.525357+00:00
-- url     : https://prove2.me/theorems/e28ec207-55e1-5bc1-b6f6-52b4b4285507
-- title:
--   Repository-namespace alias for the proved Platt GRH verification
-- statement:
--   Mechanical import of an external Lean 4 formalization; see source.
-- source:
--   calr3/ternary-goldbach Prelim/ThetaExplicit.lean

import Mathlib
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Definitions.hex_56.hex_72.Def_Helfgott_GRHPlatt
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification

open Real

namespace TernaryGoldbach

/-- Alias of the platform PlattGRH proposition under the repository namespace,
so that imported repository theorems using `[Fact TernaryGoldbach.PlattGRH]`
can be instantiated from the proved platform node. -/
abbrev PlattGRH : Prop := Helfgott.PlattGRH

/-- The proved platform verification supplies the repository Fact. -/
theorem platt_grh : TernaryGoldbach.PlattGRH :=
  WeakGoldbach.platt_grh_verification

end TernaryGoldbach


