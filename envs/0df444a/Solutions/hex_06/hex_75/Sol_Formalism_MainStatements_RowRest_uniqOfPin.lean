-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.uniqOfPin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:21:17.371971+00:00
-- url     : https://prove2.me/submissions/d358b6e0-1dce-4a66-b77a-a4c6795dd074

import Definitions.hex_3f.hex_74.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfEnergy
import Definitions.hex_99.hex_bf.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_CovarianceFormula
import Definitions.hex_01.hex_2b.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_RankOneTermInvariant
import Definitions.hex_81.hex_c5.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfFiniteEnergy
import Theorems.hex_ea.hex_46.Thm_P2M_Formalism_MainStatements_RowRest_use__5fcfc5d4930c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
namespace Formalism.MainStatements.RowRest
theorem _root_.solution : UniqOfPin := fun _ _ _ _ C hB u u' νl hP => use₇ C hB u u' νl hP
end Formalism.MainStatements.RowRest
