-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.CData.fdegAll_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:19:51.874278+00:00
-- url     : https://prove2.me/submissions/cbba46c8-cfb9-4d83-86a2-77f71ef53e94

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution : 0 ≤ fdegAll X.I X.σ X.w := by
  unfold fdegAll
  refine Finset.prod_nonneg fun v _ => ?_
  unfold fdegOf
  exact div_nonneg (by positivity) (integral_nonneg fun g => by positivity)
end Formalism.MainNotions.BridgeLemma.CData
