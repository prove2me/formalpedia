-- Prove2me | Definitions.hex_e1.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormFibreSpecialization
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormFibreSpecialization
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:43:41.79684+00:00
-- url     : https://prove2.me/theorems/e1fefa84-75a7-593d-869a-9c6ae9fc5a6e
-- title:
--   Chow Form Fibre Specialization
-- statement:
--   Definitions and structural lemmas for Chow Form Fibre Specialization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChowFormFibreSpecialization.lean

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_44.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportionalStatement
import Definitions.hex_a9.hex_df.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibrefactor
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


