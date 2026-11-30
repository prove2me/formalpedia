-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.admissible_thm_B2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:18.079153+00:00
-- url     : https://prove2.me/submissions/c45f4630-1b65-4f38-af40-ecbbeaed0127

import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Definitions.hex_be.hex_35.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_FiltrationStandardSpan
import Definitions.hex_d6.hex_7b.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_FiltrationTypeIntersection
import Definitions.hex_9a.hex_b8.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_FiltrationCoactionStable
import Definitions.hex_56.hex_a4.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_FiltrationDirectSummand
import Definitions.hex_73.hex_99.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_FiltrationMaximalQuotient
import Definitions.hex_4a.hex_52.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_HighestVectorsEqLattice
import Definitions.hex_04.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleThmB2
import Theorems.hex_5b.hex_81.Thm_Formalism_MainNotions_G_ColumnFamilies_thm_B2_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.ColumnFamilyLowerSet D :=
  fun n _ M CF => thm_B2_transfer n (br_toC M) (br_cfToC CF)
end Formalism.MainNotions.G.ColumnFamilies
