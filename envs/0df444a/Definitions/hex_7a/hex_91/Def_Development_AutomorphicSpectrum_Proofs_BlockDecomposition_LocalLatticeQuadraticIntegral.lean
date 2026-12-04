-- Prove2me | Definitions.hex_7a.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeQuadraticIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeQuadraticIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:52:43.098908+00:00
-- url     : https://prove2.me/theorems/7a91acfe-8011-5d53-b12c-d61e2b0b2da1
-- title:
--   Local Lattice Quadratic Integral
-- statement:
--   Definitions and structural lemmas for Local Lattice Quadratic Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeQuadraticIntegral.lean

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


