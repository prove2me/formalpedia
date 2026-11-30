-- Prove2me | Definitions.hex_61.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOne
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:08:04.860131+00:00
-- url     : https://prove2.me/theorems/619cebbe-ed67-58ea-8dc6-8739977bbaf5
-- title:
--   Exists Haar Measure Unipotent Radical Covolume One
-- statement:
--   Definitions and structural lemmas for Exists Haar Measure Unipotent Radical Covolume One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHaarMeasureUnipotentRadicalCovolumeOne.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_c0.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_T2SpaceGeneralLinearGroup
import Definitions.hex_09.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NsubCocompact
import Definitions.hex_71.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainCovol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
namespace GlobalTheory.NsubHaarCovol
end GlobalTheory.NsubHaarCovol


