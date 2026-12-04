-- Prove2me | Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicTorusMeasureStabiliserHaar
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicTorusMeasureStabiliserHaar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:39:04.091379+00:00
-- url     : https://prove2.me/theorems/1fe0b4da-67da-5bf5-9fce-cc23fa53f33b
-- title:
--   Exists Adelic Torus Measure Stabiliser Haar
-- statement:
--   Definitions and structural lemmas for Exists Adelic Torus Measure Stabiliser Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicTorusMeasureStabiliserHaar.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_f7.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Assembly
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
namespace GlobalTheory
end GlobalTheory


