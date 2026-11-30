-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.export_bound_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:42.278573+00:00
-- url     : https://prove2.me/submissions/90815d6a-ccbc-40ca-99c6-b2ca20751e22

import Definitions.hex_53.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_Lemma4OfRemainingStatements
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Theorems.hex_d7.hex_d5.Thm_Formalism_MainNotions_G_symbolGeneratorData_classMap_estimate_of_admissible
import Theorems.hex_c6.hex_3a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_of_field_lemma
import Theorems.hex_9f.hex_d2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_lemma_holds
import Theorems.hex_d1.hex_f3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_segment_statement_holds
import Theorems.hex_42.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_splitting_package_holds
import Theorems.hex_6d.hex_e1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_theta_kernel_expansion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ), admitted D CLa Ck Crk Cdeg →
    aux₃ D C (C + 1) C := by
  obtain ⟨C, hC, H⟩ := classMap_estimate_of_admissible
  refine ⟨C, hC, fun D CLa Ck Crk Cdeg hA => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hA3, hB1, hB2, hB3, _, hC1, hE, _⟩ := hA
  exact ⟨theta_kernel_expansion D, splitting_package_holds D, segment_statement_holds D, order_lemma_holds D, divisibility_of_field_lemma D hE,
    H D hA3 hB1 hB2 hB3 hC1 hE⟩
end Formalism.MainNotions.G.symbolGeneratorData
