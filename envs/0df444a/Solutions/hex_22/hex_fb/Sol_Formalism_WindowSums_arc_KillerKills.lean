-- Prove2me | solution 1 for Formalism.WindowSums.arc_KillerKills
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:48:08.312787+00:00
-- url     : https://prove2.me/submissions/41be1ab1-a3b9-4bc6-9906-7359ca91bdf0

import Definitions.hex_19.hex_31.Def_Formalism_WindowSums_AnnihilatorPolynomials_DistinctTerms
import Definitions.hex_14.hex_04.Def_Formalism_WindowSums_AnnihilatorPolynomials_LeOfPowMemIdealOfDistinctTerms
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
import Definitions.hex_79.hex_85.Def_Formalism_WindowSums_AnnihilatorPolynomials_EvalOneSmulDecomposition
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_77.hex_19.Def_Formalism_WindowSums_AnnihilatorPolynomials_ValProd
import Definitions.hex_fe.hex_8b.Def_Formalism_WindowSums_AnnihilatorPolynomials_WindowSum
import Definitions.hex_40.hex_91.Def_Formalism_WindowSums_AnnihilatorPolynomials_Lagrange
import Definitions.hex_39.hex_14.Def_Formalism_WindowSums_StatementRelay
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Theorems.hex_9b.hex_55.Thm_Formalism_WindowSums_annihilatorPoly_kills


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WindowSums
namespace Formalism.WindowSums
theorem _root_.solution : KillerKills := annihilatorPoly_kills
end Formalism.WindowSums
