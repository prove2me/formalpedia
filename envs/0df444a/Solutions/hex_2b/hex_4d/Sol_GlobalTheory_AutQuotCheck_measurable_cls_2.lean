-- Prove2me | solution 2 for GlobalTheory.AutQuotCheck.measurable_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:39.940692+00:00
-- url     : https://prove2.me/submissions/0fd638c1-c884-4c8e-bd18-0cc5bc9a7db9

import Mathlib
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.AutQuotCheck
variable {G : Type} [Group G] (Γ : Subgroup G)
open MeasureTheory
open scoped Pointwise
variable {G : Type} [Group G] (Γ : Subgroup G)
theorem solution [MeasurableSpace G] :
    Measurable (_root_.GlobalTheory.AutQuotCheck.cls Γ) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
