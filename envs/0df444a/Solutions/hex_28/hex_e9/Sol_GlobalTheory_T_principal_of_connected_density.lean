-- Prove2me | solution 1 for GlobalTheory.T.principal_of_connected_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:58:57.20943+00:00
-- url     : https://prove2.me/submissions/70a272dd-21e8-4811-b306-a15b07840fdb

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfConnectedDensity
import Mathlib
import Definitions.hex_70.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitChartAt
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfConnectedDensityStatement
import Theorems.hex_c8.hex_14.Thm_GlobalTheory_FlatModel_princSt_of_connSt_propZ_densSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ConnSt → GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits.PropZ → DensSt → PrincSt := by
  first | exact @GlobalTheory.FlatModel.princSt_of_connSt_propZ_densSt | exact GlobalTheory.FlatModel.princSt_of_connSt_propZ_densSt | (intros; apply GlobalTheory.FlatModel.princSt_of_connSt_propZ_densSt <;> assumption)
end _root_.GlobalTheory.T
