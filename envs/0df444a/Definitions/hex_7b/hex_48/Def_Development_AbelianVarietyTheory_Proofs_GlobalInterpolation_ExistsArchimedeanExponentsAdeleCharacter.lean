-- Prove2me | Definitions.hex_7b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsArchimedeanExponentsAdeleCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsArchimedeanExponentsAdeleCharacter
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:24:58.524227+00:00
-- url     : https://prove2.me/theorems/7b48ccac-60c7-5167-94cd-2d3aa90fb183
-- title:
--   Exists Archimedean Exponents Adele Character
-- statement:
--   Definitions and structural lemmas for Exists Archimedean Exponents Adele Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsArchimedeanExponentsAdeleCharacter.lean

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.SWQ.LamExists
end GlobalTheory.SWQ.LamExists


