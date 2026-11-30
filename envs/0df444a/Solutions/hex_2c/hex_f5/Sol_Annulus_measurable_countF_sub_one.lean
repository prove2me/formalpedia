-- Prove2me | solution 1 for Annulus.measurable_countF_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:51.83903+00:00
-- url     : https://prove2.me/submissions/58545e82-408f-40df-96a4-aff76b46d52c

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Theorems.hex_fc.hex_87.Thm_Annulus_measurable_countF


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) :
    Measurable fun x => (countF P x : ℝ≥0∞) - 1 :=
  (measurable_countF P).sub measurable_const
end Annulus
