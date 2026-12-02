-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RMul_proof_2280c4d7c5de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:56:45.455318+00:00
-- url     : https://prove2.me/submissions/0679bf1a-1a9a-43f3-b006-57d01a022c50

import Mathlib
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_30.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArIntMul
import Theorems.hex_4f.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_arInt_mul_8727189e8376
import Theorems.hex_40.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Inter_cycR_mul_c633929bbe81
import Theorems.hex_0e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AI_I2_recR_eq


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
namespace RMul
theorem _root_.solution (hInt : PtsIntegrableStatement) : RMulStatement := by
  intro K _ ι _ I P n L A B s t hP hL hA hB hs ht
  obtain ⟨-, -, -, hsP⟩ := id hs
  obtain ⟨-, -, -, htP⟩ := id ht
  rw [recR_eq, recR_eq, recR_eq, cycR_mul I hP.2.1.1 L hsP htP, arInt_mul hInt hP hL hA hB hs ht]
  ring
end RMul
end GroundTheory.Heights₂.Heights.Inter
