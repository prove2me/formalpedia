-- Prove2me | Definitions.hex_29.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnitStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:05:01.13006+00:00
-- url     : https://prove2.me/theorems/29a3b612-56f9-566e-85ec-ce6aa8b543e7
-- title:
--   Local Scaling Measure By Unit Statement
-- statement:
--   Definitions and structural lemmas for Local Scaling Measure By Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnitStatement.lean

import Mathlib
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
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


