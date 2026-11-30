-- Prove2me | Definitions.hex_9e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationBlockCountsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationBlockCountsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:17:11.711954+00:00
-- url     : https://prove2.me/theorems/9e648cb4-df99-5158-81ca-e28514bb9369
-- title:
--   Permutation Block Counts Statement
-- statement:
--   Definitions and structural lemmas for Permutation Block Counts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PermutationBlockCountsStatement.lean

import Mathlib
import Definitions.hex_9b.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationBlockCounts
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)


