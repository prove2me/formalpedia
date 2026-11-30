-- Prove2me | solution 1 for GlobalTheory.LvT.Gs_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:11:28.682764+00:00
-- url     : https://prove2.me/submissions/6cd97723-96da-4622-97e6-181e383665c0

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_14.hex_b3.Thm_GlobalTheory_LvT_dia_zero
import Theorems.hex_a0.hex_64.Thm_Formalism_MainNotions_product_first_zeroth_parts_dia_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
namespace GlobalTheory.LvT
theorem _root_.solution (v : X.A.vT) : Gs X 0 v = X.A.gauss v := by
  unfold Gs ColumnsAtT.gauss Formalism.ThetaLiftIndependence.gaussOp
  exact Finset.sum_congr rfl (fun a _ => by rw [dia_zero])
end GlobalTheory.LvT
