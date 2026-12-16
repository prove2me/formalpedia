-- Prove2me | Definitions.hex_e8.hex_d5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibreavg
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibreavg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:38:29.415495+00:00
-- url     : https://prove2.me/theorems/e8d51549-80c5-5036-be94-f5edfd51c84e
-- title:
--   XXgz Chow Mahler Fibreavg
-- statement:
--   Definitions and structural lemmas for XXgz Chow Mahler Fibreavg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzChowMahlerFibreavg.lean

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_2b.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionConeCoareaStatement
import Definitions.hex_e1.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianProjectionBallIndicatorStatement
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


