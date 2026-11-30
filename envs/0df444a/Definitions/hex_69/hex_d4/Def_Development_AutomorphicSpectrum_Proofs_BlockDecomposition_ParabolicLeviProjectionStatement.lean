-- Prove2me | Definitions.hex_69.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicLeviProjectionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicLeviProjectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:29.220977+00:00
-- url     : https://prove2.me/theorems/69d4bf80-7b61-5aa2-9679-d274db4f8513
-- title:
--   Parabolic Levi Projection Statement
-- statement:
--   Definitions and structural lemmas for Parabolic Levi Projection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicLeviProjectionStatement.lean

import Mathlib
import Definitions.hex_a9.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicLeviProjection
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


