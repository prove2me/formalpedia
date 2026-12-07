-- Prove2me | solution 2 for GroundTheory.Automorphic.RightCosetSpace.measurable_mapOfLe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:46.611015+00:00
-- url     : https://prove2.me/submissions/c17cf5f3-8961-4b05-9416-bb72fd659516

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G]
theorem solution [MeasurableSpace G] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    Measurable (mapOfLe h) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
