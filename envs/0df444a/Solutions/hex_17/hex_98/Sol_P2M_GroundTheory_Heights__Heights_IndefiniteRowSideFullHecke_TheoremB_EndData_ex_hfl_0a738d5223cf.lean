-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_EndData_ex_hfl_0a738d5223cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:28.832697+00:00
-- url     : https://prove2.me/submissions/3e59938a-6fec-4908-bf8d-cbbaa85f6e35

import Mathlib
import Definitions.hex_f3.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ExampleLimitPolynomialHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
open Shape
open EndData HostPrimes LimitData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
namespace EndData
theorem _root_.solution : EndData.ex.HFlInput :=
  ⟨ℝ, inferInstance, inferInstance, LinearMap.id, 0, fun _ => rfl, fun _ => by simp⟩
end EndData
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
