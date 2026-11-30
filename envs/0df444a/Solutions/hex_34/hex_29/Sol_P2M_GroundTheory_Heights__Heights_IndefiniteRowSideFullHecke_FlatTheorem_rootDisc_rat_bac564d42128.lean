-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FlatTheorem_rootDisc_rat_bac564d42128
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:19.51071+00:00
-- url     : https://prove2.me/submissions/16ba58cd-bb0b-43b4-8cdc-df096de4fda5

import Mathlib
import Definitions.hex_a4.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_FlatDegreeFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem
open NumberField
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem
theorem _root_.solution : rootDisc ℚ = 1 := by
  simp [rootDisc]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FlatTheorem
