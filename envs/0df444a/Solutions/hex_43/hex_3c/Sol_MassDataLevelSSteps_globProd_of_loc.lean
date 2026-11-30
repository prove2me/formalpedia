-- Prove2me | solution 1 for MassDataLevelSSteps.globProd_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:38.167324+00:00
-- url     : https://prove2.me/submissions/c48104c7-23db-4484-a612-1ef1dabcfd31

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_45.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobProdOfK2Loc
import Definitions.hex_41.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LevelCongruenceTypedPlaces
import Theorems.hex_c7.hex_41.Thm_MassDataLevelSSteps_level_local_of_typed
import Theorems.hex_0c.hex_df.Thm_MassDataLevelSSteps_globProd_of_k2Loc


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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
namespace MassDataLevelSSteps
theorem _root_.solution (hg : KgLoc) (ht : LevelCongruenceTypedPlaces) : GlobProd := globProd_of_k2Loc (level_local_of_typed hg ht)
end MassDataLevelSSteps
