-- Prove2me | solution 1 for GlobalTheory.GfTop.t2Space_afP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:56:35.376254+00:00
-- url     : https://prove2.me/submissions/c7eb246b-35bc-44ae-8d7b-479325cfcf37

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_T2SpaceAfP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKTrip GlobalTheory.HTBetti GlobalTheory.Kg IsDedekindDomain
open scoped TensorProduct Matrix.Norms.L2Operator RestrictedProduct
noncomputable section
open Topology
open GlobalTheory GlobalTheory.GfTop
open GlobalTheory.LKTrip IsDedekindDomain
variable (p : ℕ)
namespace GlobalTheory.GfTop
theorem _root_.solution : T2Space (AfP p) :=
  inferInstanceAs (T2Space (Πʳ v : AwayP p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]))
end GlobalTheory.GfTop
