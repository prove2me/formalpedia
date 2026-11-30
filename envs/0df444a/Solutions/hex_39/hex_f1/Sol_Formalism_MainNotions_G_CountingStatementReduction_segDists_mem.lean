-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.segDists_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:37:44.253054+00:00
-- url     : https://prove2.me/submissions/e57a7bfd-af1e-4c15-ab16-36d64e2a8a15

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable {n' : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    0 < (segDists TT j).get i ∧ (segDists TT j).get i < segG TT j := by
  have key : ∀ d ∈ segDists TT j, 0 < d ∧ d < segG TT j := by
    intro d h
    unfold segDists at h
    rw [Finset.mem_sort, Finset.mem_image] at h
    obtain ⟨s, hs, hsd⟩ := h
    rw [Finset.mem_filter] at hs
    rw [← hsd]
    exact ⟨hs.2.2.1, hs.2.2.2⟩
  exact key _ (List.get_mem _ _)
end Formalism.MainNotions.G.CountingStatementReduction
