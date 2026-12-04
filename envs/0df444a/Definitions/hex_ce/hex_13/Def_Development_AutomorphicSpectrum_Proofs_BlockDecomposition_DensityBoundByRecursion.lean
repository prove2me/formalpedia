-- Prove2me | Definitions.hex_ce.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundByRecursion
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundByRecursion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:54:33.901902+00:00
-- url     : https://prove2.me/theorems/ce137718-eb7b-587a-8bd6-be0df74b1a5b
-- title:
--   Density Bound By Recursion
-- statement:
--   Definitions and structural lemmas for Density Bound By Recursion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundByRecursion.lean

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
namespace GlobalTheory.CompanionTheory.DensityIter
end GlobalTheory.CompanionTheory.DensityIter


