-- Prove2me | Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameStabilizerHaarNormalisedFibreMeasure
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameStabilizerHaarNormalisedFibreMeasure
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:13:18.538492+00:00
-- url     : https://prove2.me/theorems/8073e62b-f056-5628-a422-986ed9677044
-- title:
--   Exists Frame Stabilizer Haar Normalised Fibre Measure
-- statement:
--   Definitions and structural lemmas for Exists Frame Stabilizer Haar Normalised Fibre Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameStabilizerHaarNormalisedFibreMeasure.lean

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
import Definitions.hex_03.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSelfDualMeasuresFibreFamilyExistStatement
import Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarFrameStabilizerLocalFixerSectionProductStatement
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarFrameStabiliserCompatibleFibreStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SimilitudeConjPreservesUnitaryHaarAtFinitePlaceStatement
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiVNeOneOfTrace
import Definitions.hex_72.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualTrace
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
namespace GlobalTheory.LocalStabiliserTie
end GlobalTheory.LocalStabiliserTie


