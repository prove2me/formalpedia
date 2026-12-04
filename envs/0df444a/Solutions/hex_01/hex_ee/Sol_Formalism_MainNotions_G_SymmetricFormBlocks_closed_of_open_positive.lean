-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_open_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:20:00.106977+00:00
-- url     : https://prove2.me/submissions/cd951741-c06f-4a0a-b23a-439e92e6bd38

import Definitions.hex_eb.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ThresholdsMonoNormalized
import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
import Definitions.hex_0c.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DirectionsOfPositivePart
import Theorems.hex_57.hex_00.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_directions_of_positive_part
import Theorems.hex_40.hex_b8.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_open_directions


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen5E D) : IntegralityFromMetricForLargeConstants D :=
  closed_of_open_directions D (directions_of_positive_part D h)
end Formalism.MainNotions.G.SymmetricFormBlocks
