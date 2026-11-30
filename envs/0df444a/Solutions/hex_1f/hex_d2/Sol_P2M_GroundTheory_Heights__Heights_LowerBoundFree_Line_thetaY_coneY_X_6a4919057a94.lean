-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_thetaY_coneY_X_6a4919057a94
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:17:29.417802+00:00
-- url     : https://prove2.me/submissions/980d8233-2504-4113-bbe0-dc70dc46b81b

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Theorems.hex_ac.hex_04.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inl_02ab9c1e3677
import Theorems.hex_9f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_rhoY_X_inr_ceacb9261af7
import Theorems.hex_69.hex_56.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_coe_gen_12d21276c6ec
import Theorems.hex_1b.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_xL_ne_zero_6abe86b3f4b0
import Theorems.hex_4b.hex_25.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_yLine_one_da595b259ab5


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
theorem _root_.solution (n : SY II hII) : thetaY II hII (coneY II hII (X n)) = rhoY II hII (X n) := by
    rcases n with ⟨(u | q), t⟩
    · cases u
      erw [rhoY_X_inl]
      simp only [coneY, eval₂Hom_X', thetaY, map_mul, eval₂Hom_C, eval₂_C, eval₂_X]
      simp only [thetaC, eval₂Hom_C, RingHom.comp_apply]
      rw [← map_mul]
      congr 1
      fin_cases t
      · simp [yLine]
      · show algebraMap Ω L (yLine ⟨(), 1⟩) * xL 0 = xL 1
        rw [yLine_one]
        show (gen : L) * xL 0 = xL 1
        rw [coe_gen, u, div_mul_cancel₀ _ (xL_ne_zero 0)]
    · erw [rhoY_X_inr]
      simp only [coneY, eval₂Hom_X']
      rw [map_mul]
      simp only [thetaY, eval₂Hom_C, eval₂Hom_X', thetaC]
      simp
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line
