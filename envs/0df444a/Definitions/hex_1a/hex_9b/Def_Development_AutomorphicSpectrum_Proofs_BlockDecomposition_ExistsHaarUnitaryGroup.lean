-- Prove2me | Definitions.hex_1a.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnitaryGroup
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHaarUnitaryGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:20:49.421353+00:00
-- url     : https://prove2.me/theorems/1a9b92b3-eb61-5ef0-8aea-5a3230aa82bb
-- title:
--   Exists Haar Unitary Group
-- statement:
--   Definitions and structural lemmas for Exists Haar Unitary Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHaarUnitaryGroup.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.ModelS
end GlobalTheory.CompanionTheory.ModelS


