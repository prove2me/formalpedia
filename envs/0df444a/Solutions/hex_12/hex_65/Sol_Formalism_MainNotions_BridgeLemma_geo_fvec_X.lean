-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_fvec_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:15:20.265839+00:00
-- url     : https://prove2.me/submissions/0b461f32-28d5-4c8f-9309-73f1167de538

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_be.hex_82.Thm_Formalism_MainNotions_BridgeLemma_geo_X_fvec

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
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (x : S.V) (hx : x ∈ F.X) (p : Fin (r + 1)) : S.hT (F.fvec p) x = 0 := by
  rw [← S.herm.eq x (F.fvec p), geo_X_fvec F x hx p, map_zero]
end Formalism.MainNotions.BridgeLemma
