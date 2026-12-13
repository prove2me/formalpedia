-- Prove2me | solution 3 for Kac.measurableSet_iUnion_preimage_iterate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:19.679471+00:00
-- url     : https://prove2.me/submissions/a69cc095-be35-40e9-99bd-3b3ea96ccd44

module
public import Definitions.hex_af.hex_7f.Def_Kac_Defs
public import Mathlib.Data.Real.ENatENNReal
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Average
public import Definitions.hex_09.hex_35.Def_Kac_Basic
set_option autoImplicit false
@[expose] public section
public section
open Set Filter MeasureTheory Topology
open scoped ENNReal
open Kac
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} {A : Set α}
theorem solution (hf : Measurable f) (hA : MeasurableSet A) :
    MeasurableSet (⋃ k : ℕ, f^[k] ⁻¹' A) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
