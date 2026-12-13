-- Prove2me | solution 2 for MeasureTheory.measurableSet_cylinderOn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:09.23909+00:00
-- url     : https://prove2.me/submissions/d9f0b1af-f467-40c9-a4ad-afe02f68e9be

module
public import Definitions.hex_1e.hex_67.Def_AddUN_UniversallyNull
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ClopenBox
public import Definitions.hex_ce.hex_21.Def_AddUN_CantorMeasure
set_option autoImplicit false
@[expose] public section
public section
open Set Filter Topology TopologicalSpace
open scoped ENNReal
open MeasureTheory
theorem solution (B : Finset ℕ) (v : ℕ → Bool) : MeasurableSet (cylinderOn B v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cylinderOn; first | fun_prop | continuity | measurability | simp_all | aesop)
