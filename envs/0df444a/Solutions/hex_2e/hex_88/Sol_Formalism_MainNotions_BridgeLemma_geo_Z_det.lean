-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_Z_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:12:08.203855+00:00
-- url     : https://prove2.me/submissions/72804a07-b0fc-45ef-bd49-195047331eb6

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (h : Dl F F' j ≠ 0) :
    ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)).det ≠ 0 := by
  unfold Dl leadMinorE at h
  rw [dif_pos hj] at h
  exact h
end Formalism.MainNotions.BridgeLemma
