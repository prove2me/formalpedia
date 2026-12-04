-- Prove2me | Definitions.hex_cc.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockHomeomorphStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockHomeomorphStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:25:42.93081+00:00
-- url     : https://prove2.me/theorems/ccd94a17-ea89-5292-a38a-08761af2841d
-- title:
--   Levi Block Homeomorph Statement
-- statement:
--   Definitions and structural lemmas for Levi Block Homeomorph Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviBlockHomeomorphStatement.lean

import Mathlib
import Definitions.hex_f8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockHomeomorph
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


