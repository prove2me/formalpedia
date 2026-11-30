-- Prove2me | Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzCliff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:55.224673+00:00
-- url     : https://prove2.me/theorems/447dff3c-f35c-4017-824f-0037aaee87e5
-- title:
--   Dz Cliff
-- statement:
--   Definitions and structural lemmas for Dz Cliff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzCliff.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
namespace DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
end DiscreteGroups.sglob.DzCliff


