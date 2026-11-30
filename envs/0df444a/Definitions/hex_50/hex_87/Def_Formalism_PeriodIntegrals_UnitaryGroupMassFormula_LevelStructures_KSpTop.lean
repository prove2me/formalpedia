-- Prove2me | Definitions.hex_50.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_KSpTop
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_KSpTop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:20:53.453231+00:00
-- url     : https://prove2.me/theorems/5087df7b-4c3f-523a-922d-311f73ccc4bd
-- title:
--   KSp Top
-- statement:
--   Definitions and structural lemmas for KSp Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/KSpTop.lean

import Mathlib
import Definitions.hex_9d.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_TypedNeOf
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
end MassDataLevelSSteps


