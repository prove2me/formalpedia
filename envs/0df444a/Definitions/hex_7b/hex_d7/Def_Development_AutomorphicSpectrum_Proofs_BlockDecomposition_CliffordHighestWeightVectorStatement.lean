-- Prove2me | Definitions.hex_7b.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVectorStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVectorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:05:41.489223+00:00
-- url     : https://prove2.me/theorems/7bd747d4-fb9a-54b6-a723-a73c2db457bf
-- title:
--   Clifford Highest Weight Vector Statement
-- statement:
--   Definitions and structural lemmas for Clifford Highest Weight Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVectorStatement.lean

import Mathlib
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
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


