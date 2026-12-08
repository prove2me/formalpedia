-- Prove2me | solution 3 for GlobalTheory.AutQuotCheck.measurable_cls
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:33.212812+00:00
-- url     : https://prove2.me/submissions/193ccf41-576e-42c8-8c7b-2a7533447570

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold _root_.GlobalTheory.AutQuotCheck.cls; first | fun_prop | continuity | measurability | simp_all | aesop)
