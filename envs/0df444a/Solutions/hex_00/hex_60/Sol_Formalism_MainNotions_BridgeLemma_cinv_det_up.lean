-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cinv_det_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:51:01.32763+00:00
-- url     : https://prove2.me/submissions/27c095f9-aaf7-4362-acf1-8dbacd398079

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv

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
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {U : Matrix (Fin n) (Fin n) K} (hU : IsUpUni U) : U.det = 1 := by
  have hT : U.BlockTriangular id := fun i j hij => (hU i j).1 hij
  rw [Matrix.det_of_upperTriangular hT]
  exact Finset.prod_eq_one (fun i _ => (hU i i).2 rfl)
end Formalism.MainNotions.BridgeLemma
