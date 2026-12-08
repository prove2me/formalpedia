-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.packet_of_third_proposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:41:22.090477+00:00
-- url     : https://prove2.me/submissions/2b753e85-20f3-485c-b1bc-570e1d302520

import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slope_proposition_family
import Theorems.hex_1a.hex_7c.Thm_Formalism_MainNotions_flipTwoThree_familySupBound_holds
import Theorems.hex_5e.hex_ac.Thm_Formalism_MainNotions_flipTwoThree_family_bound_of_period_theta_lowering
import Theorems.hex_0b.hex_e8.Thm_Formalism_MainNotions_flipTwoThree_family_first_bound_of_theta
import Theorems.hex_d9.hex_81.Thm_Formalism_MainNotions_flipTwoThree_family_mass_count_bound
import Theorems.hex_32.hex_66.Thm_Formalism_MainNotions_flipTwoThree_propZ_second_holds
import Theorems.hex_6c.hex_6c.Thm_Formalism_MainNotions_flipTwoThree_theorem_three_family_large_constant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h6 : Link6F) : KudlaFamilyOfMinkowskiTransference := by
  unfold Link6F at h6
  unfold KudlaFamilyOfMinkowskiTransference
  intro eps Fm hF hT _ hTr _
  unfold KudlaFamilyStatement AdmF ConclusionOnFamily
  rintro ⟨a1, a2, -, -, a6, -⟩
  exact ⟨family_mass_count_bound Fm, family_first_bound_of_theta Fm a2, theorem_three_family_large_constant Fm, family_bound_of_period_theta_lowering Fm a1 a2 a6, slope_proposition_family Fm,
    h6 eps Fm hF hT hTr, familySupBound_holds Fm, propZ_second_holds⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
