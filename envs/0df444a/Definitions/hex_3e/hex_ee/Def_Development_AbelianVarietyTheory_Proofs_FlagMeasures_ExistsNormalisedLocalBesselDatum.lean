-- Prove2me | Definitions.hex_3e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormalisedLocalBesselDatum
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNormalisedLocalBesselDatum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:08:27.763571+00:00
-- url     : https://prove2.me/theorems/3eee156c-8e8b-510c-8eb7-0021c91a3883
-- title:
--   Exists Normalised Local Bessel Datum
-- statement:
--   Definitions and structural lemmas for Exists Normalised Local Bessel Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsNormalisedLocalBesselDatum.lean

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_f6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTwoSidedHaarOfLeftInvariantProbabilityCompactUStatement
import Definitions.hex_7b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWContinuousUnitaryIrreducibleStatement
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.ThA
open Formalism.FourierDecayAlt MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
end GlobalTheory.ThA


