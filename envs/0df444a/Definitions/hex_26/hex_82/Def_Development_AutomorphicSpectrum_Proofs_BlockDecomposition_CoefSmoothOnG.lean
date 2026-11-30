-- Prove2me | Definitions.hex_26.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefSmoothOnG
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefSmoothOnG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:42:55.370535+00:00
-- url     : https://prove2.me/theorems/26825404-cac7-5b01-bb50-36175fa7e861
-- title:
--   Coef Smooth On G
-- statement:
--   Definitions and structural lemmas for Coef Smooth On G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoefSmoothOnG.lean

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.CoefSmooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.CoefSmooth


