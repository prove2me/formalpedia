-- Prove2me | solution 3 for FourierJacobi.Valuations.localFieldValuation_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:47:14.590757+00:00
-- url     : https://prove2.me/submissions/31b5739e-37a6-4beb-9ce1-46621b9d8db5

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold localFieldValuation; first | rfl | simp_all | ring | omega | grind | aesop)
