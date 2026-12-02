-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.counting_statement_of_digit_class_rank_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:36.501449+00:00
-- url     : https://prove2.me/submissions/d65678ea-1daf-4194-ab7d-b0d433273172

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_f1.hex_b9.Thm_Formalism_MainNotions_G_CountingStatementReduction_counting_theorem_of_remaining_sum
import Theorems.hex_23.hex_41.Thm_Formalism_MainNotions_G_CountingStatementReduction_remaining_of_segment_bound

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
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst) (hCYb : 1 ≤ CYb)
    (hC : 1 ≤ C) (h11 : adm11 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X) (hrk : RestRk C0 CE1 CE2 X)
    (h : SegmentWeightedCountingBound C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X) : Conclusion1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X :=
  counting_theorem_of_remaining_sum D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X h11 hrk
    (remaining_of_segment_bound C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X hCYb hC h)
end Formalism.MainNotions.G.CountingStatementReduction
