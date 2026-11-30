-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_zero_groups_449f738490f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:06:50.464845+00:00
-- url     : https://prove2.me/submissions/828fc9d3-bc29-473b-a878-90129d13b8ed

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_e4.hex_23.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_C_3fc881cfbf25

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (h : HermNorm n) (δ : ℕ) {g : MvPolynomial (Fin 0 × Fin n) ℚ} (hg : g ≠ 0) :
    chowHtAt h 0 δ g = 0 := by
  have h0 : chowHtAt h 0 δ g = chowHtAt h 0 0 g := by simp [chowHtAt]
  rw [h0, eq_C_of_isEmpty g]
  rw [eq_C_of_isEmpty g] at hg
  exact chowHtAt_C h 0 fun hc => hg (by rw [hc, map_zero])
end GroundTheory.Heights₂.Heights.ChowHeightRecQ
