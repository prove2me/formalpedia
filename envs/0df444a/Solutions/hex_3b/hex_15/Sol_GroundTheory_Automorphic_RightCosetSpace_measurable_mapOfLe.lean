-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.measurable_mapOfLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:21:24.493999+00:00
-- url     : https://prove2.me/submissions/ff6530f7-7fbb-4950-8800-79d3a7d5ccb2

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
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution [MeasurableSpace G] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    Measurable (mapOfLe h) :=
  measurable_from_quotient.2 measurable_quotient_mk''
end GroundTheory.Automorphic.RightCosetSpace
