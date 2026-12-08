-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.stmtE_of_rests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:21:17.291847+00:00
-- url     : https://prove2.me/submissions/32ceb79e-a507-48a3-9efc-640b8771b3cc

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
import Theorems.hex_ba.hex_54.Thm_Formalism_MainNotions_TestSideCounting_theorem_II_closed_of_test_bound
import Theorems.hex_4e.hex_b0.Thm_Formalism_MainNotions_TestSideCounting_test_bound_of_two_halves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7)
    (h : ∀ CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ,
      RestCloudB D CLa Ck Crk Cdeg ∧ RestFlat D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) : tableLineDegreeFive.ClosedFormOfAdmitted D := by
  obtain ⟨C, _, H⟩ := theorem_II_closed_of_test_bound
  intro CLa Ck Crk Cdeg hA
  obtain ⟨h1, h2⟩ := h CLa Ck Crk Cdeg C (C + 1) C 26 2 24 60
  exact H D CLa Ck Crk Cdeg hA (test_bound_of_two_halves D CLa Ck Crk Cdeg C (C + 1) C 26 2 24 60 h1 h2)
end Formalism.MainNotions.TestSideCounting
