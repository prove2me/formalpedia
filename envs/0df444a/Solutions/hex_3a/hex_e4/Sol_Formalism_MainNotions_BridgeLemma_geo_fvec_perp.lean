-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_fvec_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:45.301223+00:00
-- url     : https://prove2.me/submissions/fd4f7140-8100-4860-95ef-82de7ba6b415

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
theorem _root_.solution (F : FlagG S r T) (p : Fin (r + 1)) : F.fvec p ∈ perpS S F.X := by
  show ∀ x ∈ F.X, S.hT x (F.fvec p) = 0
  exact fun x hx => geo_X_fvec F x hx p
end Formalism.MainNotions.BridgeLemma
