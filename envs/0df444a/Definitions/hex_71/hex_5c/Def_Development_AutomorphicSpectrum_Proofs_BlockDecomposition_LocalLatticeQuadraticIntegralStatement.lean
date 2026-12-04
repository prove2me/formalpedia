-- Prove2me | Definitions.hex_71.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeQuadraticIntegralStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeQuadraticIntegralStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:04:46.727341+00:00
-- url     : https://prove2.me/theorems/715cdf0d-3574-5266-bd0b-759674133083
-- title:
--   Local Lattice Quadratic Integral Statement
-- statement:
--   Definitions and structural lemmas for Local Lattice Quadratic Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeQuadraticIntegralStatement.lean

import Mathlib
import Definitions.hex_7a.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeQuadraticIntegral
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


