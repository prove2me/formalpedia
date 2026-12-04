-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_orthogonal_splitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:08.879582+00:00
-- url     : https://prove2.me/submissions/b4d782fb-173a-4dfa-8121-78d4f28b6cdc

import Definitions.hex_74.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthBasisLat
import Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
import Definitions.hex_7e.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalSplitting
import Theorems.hex_4e.hex_1a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_freeLat_proved
import Theorems.hex_75.hex_b1.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_integralityFromMetric_of_orthBasisLat
import Theorems.hex_d5.hex_e0.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthBasisLat_of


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
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hS : OrthSplit) (hG : GoodLeSmall) (h : RestWinE D) :
    Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D :=
  integralityFromMetric_of_orthBasisLat D (orthBasisLat_of freeLat_proved hS) hG h
end Formalism.MainNotions.G.SymmetricFormBlocks
