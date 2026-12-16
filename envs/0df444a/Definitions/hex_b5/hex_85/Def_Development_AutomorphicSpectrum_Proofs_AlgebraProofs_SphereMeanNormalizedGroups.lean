-- Prove2me | Definitions.hex_b5.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanNormalizedGroups
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanNormalizedGroups
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:40:09.007992+00:00
-- url     : https://prove2.me/theorems/b585e5d8-4b28-57e0-9fc4-8d12287b6e66
-- title:
--   Sphere Mean Normalized Groups
-- statement:
--   Definitions and structural lemmas for Sphere Mean Normalized Groups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanNormalizedGroups.lean

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal


