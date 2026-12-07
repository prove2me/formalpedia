-- Prove2me | Definitions.hex_f0.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSchwartzBruhatCompactSupportNonzeroStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSchwartzBruhatCompactSupportNonzeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:14.128748+00:00
-- url     : https://prove2.me/theorems/f076631d-9037-5e0a-8215-f089f7306298
-- title:
--   Exists Schwartz Bruhat Compact Support Nonzero Statement
-- statement:
--   Definitions and structural lemmas for Exists Schwartz Bruhat Compact Support Nonzero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSchwartzBruhatCompactSupportNonzeroStatement.lean

import Mathlib
import Definitions.hex_bd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSchwartzBruhatCompactSupportNonzero
import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_71.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TraceGramDetNeZero
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_2a.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuples
import Definitions.hex_b1.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteComponentCoordinatesAction
import Definitions.hex_dc.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TupOfCv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta
open scoped TensorProduct ENNReal Matrix NumberField.AdeleRing


