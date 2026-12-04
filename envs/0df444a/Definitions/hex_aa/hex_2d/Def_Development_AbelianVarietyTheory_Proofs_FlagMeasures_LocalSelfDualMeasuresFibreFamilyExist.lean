-- Prove2me | Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSelfDualMeasuresFibreFamilyExist
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSelfDualMeasuresFibreFamilyExist
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:42:11.405899+00:00
-- url     : https://prove2.me/theorems/aa2dd0a8-8374-5981-ac4a-7129d0a22ac8
-- title:
--   Local Self Dual Measures Fibre Family Exist
-- statement:
--   Definitions and structural lemmas for Local Self Dual Measures Fibre Family Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSelfDualMeasuresFibreFamilyExist.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_f7.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Assembly
import Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTupleGramDetNeZero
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
namespace GlobalTheory.LocalFibre
end GlobalTheory.LocalFibre


