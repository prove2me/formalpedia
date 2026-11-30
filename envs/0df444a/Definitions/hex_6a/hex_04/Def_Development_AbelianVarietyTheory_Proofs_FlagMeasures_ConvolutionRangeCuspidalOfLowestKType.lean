-- Prove2me | Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionRangeCuspidalOfLowestKType
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConvolutionRangeCuspidalOfLowestKType
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T18:51:23.744132+00:00
-- url     : https://prove2.me/theorems/6a04c0c9-997d-56a9-b847-5cbc1872ca48
-- title:
--   Convolution Range Cuspidal Of Lowest KType
-- statement:
--   Definitions and structural lemmas for Convolution Range Cuspidal Of Lowest KType, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConvolutionRangeCuspidalOfLowestKType.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_39.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfUnipotentFibreIntegralsVanishStatement
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealUnipotentIntegralDiscreteSeriesVanishStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
namespace GlobalTheory.Dec
end GlobalTheory.Dec


