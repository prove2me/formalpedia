-- Prove2me | solution 2 for FourierJacobi.Valuations.localFieldValuation_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:54:10.326383+00:00
-- url     : https://prove2.me/submissions/459689cc-8d60-48cf-a01e-e0817e71b121

import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Lean.Elab.Tactic.Omega
import Definitions.hex_6f.hex_36.Def_FourierJacobi_Valuations_LocalField
set_option autoImplicit false
noncomputable section
open scoped WithZero
open FourierJacobi FourierJacobi.Valuations
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
theorem solution (x : K) :
    localFieldValuation K x ≠ ⊤ ↔ x ≠ 0 := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
