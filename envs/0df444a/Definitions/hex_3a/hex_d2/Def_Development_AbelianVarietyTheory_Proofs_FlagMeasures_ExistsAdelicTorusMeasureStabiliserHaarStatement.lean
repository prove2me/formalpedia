-- Prove2me | Definitions.hex_3a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicTorusMeasureStabiliserHaarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicTorusMeasureStabiliserHaarStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:01:51.048351+00:00
-- url     : https://prove2.me/theorems/3ad2b7bf-71af-5444-8a61-4035709ee47a
-- title:
--   Exists Adelic Torus Measure Stabiliser Haar Statement
-- statement:
--   Definitions and structural lemmas for Exists Adelic Torus Measure Stabiliser Haar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicTorusMeasureStabiliserHaarStatement.lean

import Mathlib
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicTorusMeasureStabiliserHaar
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


