-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_bcb85f3783ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:39:42.633798+00:00
-- url     : https://prove2.me/submissions/7b35a244-7937-4db0-9173-8c03b9b0e98f

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Theorems.hex_1f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_X_6a4919057a94

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
theorem _root_.solution (f : MRing (linePl II hII).ιY) : thetaY II hII (coneY II hII f) = rhoY II hII f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [coneY, thetaY]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, map_mul, thetaY_coneY_X]
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
