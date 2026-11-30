-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.segPos_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:20.535412+00:00
-- url     : https://prove2.me/submissions/cb2ee2b1-00ef-46e4-9993-5bad913a7956

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_cc.hex_cb.Thm_Formalism_MainNotions_G_CountingStatementReduction_posAdd_cdist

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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    segPos TT j i ∈ TT := by
  have h : (segDists TT j).get i ∈ segDists TT j := List.get_mem _ _
  unfold segDists at h
  rw [Finset.mem_sort, Finset.mem_image] at h
  obtain ⟨s, hs, heq⟩ := h
  have : segPos TT j i = s := by
    unfold segPos
    rw [show (segDists TT j).get i = cdist (segStart TT j) s from heq.symm]
    exact posAdd_cdist _ _
  rw [this]
  exact (Finset.mem_filter.1 hs).1
end Formalism.MainNotions.G.CountingStatementReduction
