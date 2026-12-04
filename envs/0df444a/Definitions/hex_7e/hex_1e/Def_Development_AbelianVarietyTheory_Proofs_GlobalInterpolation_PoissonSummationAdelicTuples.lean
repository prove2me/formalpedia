-- Prove2me | Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PoissonSummationAdelicTuples
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PoissonSummationAdelicTuples
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T21:03:37.847468+00:00
-- url     : https://prove2.me/theorems/7e1e2675-f2bd-5568-99e4-d992ebbbb127
-- title:
--   Poisson Summation Adelic Tuples
-- statement:
--   Definitions and structural lemmas for Poisson Summation Adelic Tuples, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PoissonSummationAdelicTuples.lean

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_08.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RapidDecayAdelicIntegrablePeriodisationContinuouStatement
import Definitions.hex_d7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicFourierSeriesOfSummableCoefficientsStatement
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
namespace GlobalTheory.SWQ.PoissonSum
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
end GlobalTheory.SWQ.PoissonSum


