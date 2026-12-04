-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_symmetric_dims
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:06:06.185162+00:00
-- url     : https://prove2.me/submissions/bc779d93-abc0-4236-b594-c10f472d7524

import Definitions.hex_56.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowLevelDimOnAdmissible
import Definitions.hex_c5.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimCondition
import Definitions.hex_4c.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowOnAdmissible
import Theorems.hex_12.hex_9c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_windows_of_symmetric_dims
import Theorems.hex_a8.hex_df.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_symmetric_windows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hF : RestFunY) (hO : OrthLat) (h : SymmetryWindowOnAdmissible D) : IntegralityFromMetricForLargeConstants D :=
  closed_of_symmetric_windows D hF hO (windows_of_symmetric_dims D h)
end Formalism.MainNotions.G.SymmetricFormBlocks
