-- Prove2me | solution 1 for MassDataLevelSSteps.global_product_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:55.448043+00:00
-- url     : https://prove2.me/submissions/7ea40a1c-4550-4808-bef1-bf419d59fff4

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_93.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uGrpHolds
import Definitions.hex_aa.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uLeKfHolds
import Definitions.hex_5f.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelCongruenceOf
import Theorems.hex_2b.hex_2c.Thm_MassDataLevelSSteps_surjKH_of
import Theorems.hex_b6.hex_2f.Thm_MassDataLevelSSteps_conjugate_level_congruence_of
import Theorems.hex_27.hex_3e.Thm_MassDataLevelSSteps_compH_holds
import Theorems.hex_ad.hex_4e.Thm_MassDataLevelSSteps_compK_holds
import Theorems.hex_d7.hex_7b.Thm_MassDataLevelSSteps_globProd_of
import Theorems.hex_26.hex_a3.Thm_MassDataLevelSSteps_k2uGrp_holds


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
namespace MassDataLevelSSteps
theorem _root_.solution (hg : GlueHA) (hi : TensInj) (hl : LevelCongruenceLocal) : GlobProd :=
  globProd_of compH_holds compK_holds k2uGrp_holds (surjKH_of hg hi) (conjugate_level_congruence_of hl)
end MassDataLevelSSteps
