-- Prove2me | Definitions.hex_de.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorPowerIntegral
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorPowerIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:01:39.758792+00:00
-- url     : https://prove2.me/theorems/de2f854f-c864-4ad6-a6e1-4bcf2979971a
-- title:
--   Tensor Power Integral
-- statement:
--   Definitions and structural lemmas for Tensor Power Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/TensorPowerIntegral.lean

import Mathlib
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
open scoped InnerProductSpace Kronecker
namespace GlobalTheory.CompanionTheory.ZuckTens
open scoped Matrix.Norms.Elementwise
end GlobalTheory.CompanionTheory.ZuckTens


