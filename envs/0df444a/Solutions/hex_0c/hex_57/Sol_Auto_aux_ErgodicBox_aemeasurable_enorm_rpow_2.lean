-- Prove2me | solution 2 for Auto.aux_ErgodicBox.aemeasurable_enorm_rpow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:03.429079+00:00
-- url     : https://prove2.me/submissions/205772ad-188a-437f-93f3-05c034b63e7f

module
public import Mathlib
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_ErgodicBox
open MeasureTheory Set
open scoped ENNReal BigOperators
theorem solution {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (p : ℝ) :
    AEMeasurable (fun x ↦ ‖f x‖ₑ ^ p) μ := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AEMeasurable; first | fun_prop | continuity | measurability | simp_all | aesop)
