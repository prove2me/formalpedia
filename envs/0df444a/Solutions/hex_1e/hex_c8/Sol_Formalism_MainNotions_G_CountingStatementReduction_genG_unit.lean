-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.genG_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:08:42.357868+00:00
-- url     : https://prove2.me/submissions/2e676140-2ba1-45ce-9de6-b2d410044cb4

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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution : IsUnit (aeval (fun x : Fin n × Fin n => genG O n x.1 x.2) (genMat O n).det) := by
  rw [aeval_genMat_det]; exact genG_det_unit O n
end Formalism.MainNotions.G.CountingStatementReduction
