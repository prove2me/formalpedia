-- Prove2me | Definitions.hex_1b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjPowOfMulEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjPowOfMulEqOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:47:42.696145+00:00
-- url     : https://prove2.me/theorems/1bc2a312-0c14-5733-b0ea-3b55c2faf864
-- title:
--   Conj Pow Of Mul Eq One
-- statement:
--   Definitions and structural lemmas for Conj Pow Of Mul Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ConjPowOfMulEqOne.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentOfTracePowEqSize
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RingOfIntegersEqZeroOfNatCastDvdOfNormEmbeddingL
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_88.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfLeftEigenvectorOfLattice
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatUnipMapMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.NearElement
end GlobalTheory.NearElement


