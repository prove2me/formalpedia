-- Prove2me | solution 1 for Formalism.MainNotions.BridgeDS3.discrete_series_exists_fallback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:56:06.70691+00:00
-- url     : https://prove2.me/submissions/d873261e-79ac-4595-8431-8d41ebe55842

import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Theorems.hex_10.hex_cf.Thm_Formalism_MainNotions_BridgeDS3_discrete_series_exists_gapped
import Theorems.hex_6d.hex_bd.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_exists_fallback_of_exists_gapped


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeDS3
open Formalism.MainNotions Formalism.MainNotions.S
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.DiscreteSeriesExistsG]
namespace Formalism.MainNotions.BridgeDS3
theorem _root_.solution : DiscreteSeriesWeylDimension.DiscreteSeriesExistsFallback :=
  DiscreteSeriesWeylDimension.exists_fallback_of_exists_gapped discrete_series_exists_gapped
end Formalism.MainNotions.BridgeDS3
