-- Prove2me | Definitions.hex_5c.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExteriorPowerIntegral
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExteriorPowerIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:51:45.822327+00:00
-- url     : https://prove2.me/theorems/5c8a8e9f-ffb8-5c62-83f0-c9a921a38dbc
-- title:
--   Exterior Power Integral
-- statement:
--   Definitions and structural lemmas for Exterior Power Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExteriorPowerIntegral.lean

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker ContDiff
namespace GlobalTheory.CompanionTheory.ZuckWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory.CompanionTheory.ZuckWedge


