-- Prove2me | solution 1 for GlobalTheory.PZ.LTModel.cycK_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:58.223327+00:00
-- url     : https://prove2.me/submissions/3e7a59c3-9658-43fa-b61e-77be8de9dd08

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LubinTateSeriesEqOfCoeffOneEq
import Theorems.hex_66.hex_fb.Thm_GlobalTheory_PZ_LTModel_ltData
import Theorems.hex_b1.hex_56.Thm_GlobalTheory_PZ_LTModel_not_ltData_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Filter Topology
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTModel
namespace GlobalTheory.PZ.LTModel
theorem _root_.solution : cycK ≠ 1 := fun h => by
  obtain ⟨z, hz⟩ := ltData
  exact not_ltData_one z (h ▸ hz)
end GlobalTheory.PZ.LTModel
