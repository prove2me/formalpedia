-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma_rep_one_apply__82eee66578c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:28.670512+00:00
-- url     : https://prove2.me/submissions/cbeec2cb-c74a-4a8c-8b1f-58fbac07d3f6

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity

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
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (σ : G →* (H →L[ℂ] H)) (x : H) : σ 1 x = x := by
  rw [map_one, ContinuousLinearMap.one_apply]
end Formalism.MainNotions.BridgeLemma
