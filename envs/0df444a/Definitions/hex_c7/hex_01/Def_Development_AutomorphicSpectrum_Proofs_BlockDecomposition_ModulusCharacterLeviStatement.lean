-- Prove2me | Definitions.hex_c7.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharacterLeviStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharacterLeviStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:27:54.31954+00:00
-- url     : https://prove2.me/theorems/c7011459-9fa5-519e-b891-5e5cfcf76376
-- title:
--   Modulus Character Levi Statement
-- statement:
--   Definitions and structural lemmas for Modulus Character Levi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharacterLeviStatement.lean

import Mathlib
import Definitions.hex_2b.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharacterLevi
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


