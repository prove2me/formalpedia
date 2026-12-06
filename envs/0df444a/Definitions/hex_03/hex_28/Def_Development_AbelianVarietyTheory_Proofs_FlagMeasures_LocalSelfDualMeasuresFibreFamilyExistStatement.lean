-- Prove2me | Definitions.hex_03.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSelfDualMeasuresFibreFamilyExistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSelfDualMeasuresFibreFamilyExistStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:05:10.363374+00:00
-- url     : https://prove2.me/theorems/032833f7-6b2f-55f8-a2a3-814aab0b6de2
-- title:
--   Local Self Dual Measures Fibre Family Exist Statement
-- statement:
--   Definitions and structural lemmas for Local Self Dual Measures Fibre Family Exist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSelfDualMeasuresFibreFamilyExistStatement.lean

import Mathlib
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSelfDualMeasuresFibreFamilyExist
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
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


