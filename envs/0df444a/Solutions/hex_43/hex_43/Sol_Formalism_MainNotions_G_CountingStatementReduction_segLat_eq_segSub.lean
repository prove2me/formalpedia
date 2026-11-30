-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.segLat_eq_segSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:10:27.482587+00:00
-- url     : https://prove2.me/submissions/2e932b0f-5eb0-4c3a-bb0f-e39b2dafb56b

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
variable {s : ℕ} (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p r : ℕ) [NeZero r]
  (S : SegData s)
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) :
    segLat O p r S aTop aPlus m = segSub O p r S aTop (fun b => blockLat O p r S aTop aPlus m b) := rfl
end Formalism.MainNotions.G.CountingStatementReduction
