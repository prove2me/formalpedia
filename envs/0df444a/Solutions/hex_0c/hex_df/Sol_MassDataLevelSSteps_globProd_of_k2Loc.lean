-- Prove2me | solution 1 for MassDataLevelSSteps.globProd_of_k2Loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:48.293981+00:00
-- url     : https://prove2.me/submissions/bc48eaa8-b770-452d-b75a-5e027064f944

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_14.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_TensInjHolds
import Definitions.hex_fd.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_EventuallyStruct
import Definitions.hex_45.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobProdOfK2Loc
import Theorems.hex_19.hex_33.Thm_MassDataLevelSSteps_glueHA_holds
import Theorems.hex_2f.hex_22.Thm_MassDataLevelSSteps_global_product_of_local
import Theorems.hex_ac.hex_4c.Thm_MassDataLevelSSteps_tensInj_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped TensorProduct
namespace MassDataLevelSSteps
theorem _root_.solution (hl : LevelCongruenceLocal) : GlobProd := global_product_of_local glueHA_holds tensInj_holds hl
end MassDataLevelSSteps
