-- Prove2me | Definitions.hex_fb.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviDoubleCosetIntersection
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviDoubleCosetIntersection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:06.473319+00:00
-- url     : https://prove2.me/theorems/fba084f2-674b-575a-bd6e-7d06f5f1170a
-- title:
--   Levi Double Coset Intersection
-- statement:
--   Definitions and structural lemmas for Levi Double Coset Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviDoubleCosetIntersection.lean

import Mathlib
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
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical leviPar normLeviParSqrtModular)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)


