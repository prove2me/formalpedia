-- Prove2me | Definitions.hex_d6.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:48.205778+00:00
-- url     : https://prove2.me/theorems/d635050a-ce0b-56fa-a265-3f8eb5e1ac1b
-- title:
--   Highest Weight Tensor Decomposition
-- statement:
--   Definitions and structural lemmas for Highest Weight Tensor Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightTensorDecomposition.lean

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_4f.hex_62.Def_Development_AutomorphicSpectrum_Definitions_JetCones_SymCapRev
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_a0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_EvFirst
import Definitions.hex_51.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_GraphExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
namespace GlobalTheory.CompanionTheory.RealCount.ExtHw
end GlobalTheory.CompanionTheory.RealCount.ExtHw


