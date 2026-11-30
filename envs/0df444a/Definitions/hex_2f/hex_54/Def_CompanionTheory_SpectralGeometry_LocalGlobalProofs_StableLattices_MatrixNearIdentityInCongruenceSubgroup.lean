-- Prove2me | Definitions.hex_2f.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MatrixNearIdentityInCongruenceSubgroup
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MatrixNearIdentityInCongruenceSubgroup
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T09:52:32.869813+00:00
-- url     : https://prove2.me/theorems/2f547291-9315-4a4b-9a34-82c035394920
-- title:
--   Matrix Near Identity In Congruence Subgroup
-- statement:
--   Definitions and structural lemmas for Matrix Near Identity In Congruence Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/MatrixNearIdentityInCongruenceSubgroup.lean

import Mathlib
import Definitions.hex_32.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EntryMulSubOne
import Definitions.hex_35.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.CompanionTheory.CartGL
section SlopeTestRemainingChoices
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] {n : ℕ}
end SlopeTestRemainingChoices
end GlobalTheory.CompanionTheory.CartGL


