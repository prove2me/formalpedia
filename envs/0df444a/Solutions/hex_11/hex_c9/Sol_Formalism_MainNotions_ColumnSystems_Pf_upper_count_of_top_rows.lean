-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.upper_count_of_top_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:22.215201+00:00
-- url     : https://prove2.me/submissions/3a6a42ee-59ed-47b8-82d1-dace5c16e510

import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Theorems.hex_6c.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_restSTopRows_of
import Theorems.hex_da.hex_15.Thm_Formalism_MainNotions_ColumnSystems_Pf_restCountUp_of_STop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) (hNB : NumBranchAt) (h : LeadingRowsBeyondThreshold) : RestCountUp :=
  restCountUp_of_STop hCD hNB (restSTopRows_of h)
end Formalism.MainNotions.ColumnSystems.Pf
