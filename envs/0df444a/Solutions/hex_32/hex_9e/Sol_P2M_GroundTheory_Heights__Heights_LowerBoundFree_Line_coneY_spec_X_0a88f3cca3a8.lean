-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coneY_spec_X_0a88f3cca3a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:50:30.023862+00:00
-- url     : https://prove2.me/submissions/97a95f57-4382-4930-a437-b36bc504c6e9

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Theorems.hex_69.hex_95.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_pluecker_line_16cf2b0f0aea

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
theorem _root_.solution (n : SY II hII) :
    MvPolynomial.map (algebraMap (MvPolynomial (GIdx II hII) Ω) (linePl II hII).ΩY) (coneY II hII (X n)) =
      mConeMap (linePl II hII).yY (X n) := by
    rcases n with ⟨(⟨⟩ | q), t⟩
    · simp [coneY, mConeMap, PlueckerData.yY, PlueckerData.ofΩ]
      rfl
    · simp only [coneY, eval₂Hom_X', mConeMap, aeval_X]
      rw [map_mul, map_C, map_X]
      rw [show (linePl II hII).yY ⟨Sum.inr q, t⟩ = (linePl II hII).gvar () (0 : Fin 2) t from
        pluecker_line II hII q t]
      rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
