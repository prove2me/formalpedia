-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.scal_xv_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:34:27.56736+00:00
-- url     : https://prove2.me/submissions/c5ef336d-3b80-402f-b1a7-1be55e6dffb6

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal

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
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (e v y : S.V) (hy : S.hT e y = 0) : xv S e v y = S.hT v y • e := by
  show brS S y v • e - brS S y e • v = _
  unfold brS
  rw [hy, zero_smul, sub_zero]
end Formalism.MainNotions.BridgeLemma
