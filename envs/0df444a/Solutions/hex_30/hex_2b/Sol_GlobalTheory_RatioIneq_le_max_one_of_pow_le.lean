-- Prove2me | solution 1 for GlobalTheory.RatioIneq.le_max_one_of_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:43:56.319654+00:00
-- url     : https://prove2.me/submissions/8ec9bba9-90a8-4b9b-87d0-4774c5c28e30

import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumAddInvLeOfConsecutiveRatioBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff
open GlobalTheory GlobalTheory.RatioIneq
namespace GlobalTheory.RatioIneq
theorem _root_.solution {x c : ℝ} {a : ℕ} (ha : a ≠ 0) (h : x ^ a ≤ c) : x ≤ max 1 c := by
  rcases le_total x 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact (le_self_pow₀ h1 ha).trans (h.trans (le_max_right _ _))
end GlobalTheory.RatioIneq
