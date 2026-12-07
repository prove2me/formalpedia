-- Prove2me | solution 2 for Kac.measurableSet_iUnion_preimage_iterate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:49.996215+00:00
-- url     : https://prove2.me/submissions/dd4bee4d-2cf0-44be-9628-7f2f90f18c93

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
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
