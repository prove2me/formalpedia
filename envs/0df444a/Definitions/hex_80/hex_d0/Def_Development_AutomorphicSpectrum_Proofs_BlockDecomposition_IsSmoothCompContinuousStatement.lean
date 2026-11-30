-- Prove2me | Definitions.hex_80.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCompContinuousStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCompContinuousStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:29:34.096804+00:00
-- url     : https://prove2.me/theorems/80d011a5-69fc-4703-b7e4-a183e2bb4bf8
-- title:
--   Is Smooth Comp Continuous Statement
-- statement:
--   Definitions and structural lemmas for Is Smooth Comp Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSmoothCompContinuousStatement.lean

import Mathlib
import Definitions.hex_89.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCompContinuous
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


