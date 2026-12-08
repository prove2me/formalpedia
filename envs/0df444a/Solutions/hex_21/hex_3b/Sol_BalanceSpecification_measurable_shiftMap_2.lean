-- Prove2me | solution 2 for BalanceSpecification.measurable_shiftMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:39.943482+00:00
-- url     : https://prove2.me/submissions/165e24a8-e277-4b73-97c0-403a24772d15

module
public import Definitions.hex_68.hex_27.Def_BalanceSpecificaton_Periodicity
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Tactic
public import Definitions.hex_a5.hex_34.Def_BalanceSpecificaton_Measures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory
open BalanceSpecification
variable {A : Type*} [TopologicalSpace A]
variable [Fintype A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
theorem solution (X : ShiftSpace A) : Measurable (shiftMap X) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold shiftMap; first | fun_prop | continuity | measurability | simp_all | aesop)
