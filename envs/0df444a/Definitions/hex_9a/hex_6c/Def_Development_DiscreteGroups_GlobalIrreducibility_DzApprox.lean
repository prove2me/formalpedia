-- Prove2me | Definitions.hex_9a.hex_6c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzApprox
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzApprox
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:47:16.784217+00:00
-- url     : https://prove2.me/theorems/9a6c40b5-416a-50a8-9cb4-fff1e8dfcd9a
-- title:
--   Dz Approx
-- statement:
--   Definitions and structural lemmas for Dz Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzApprox.lean

import Mathlib
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
set_option linter.all false
noncomputable section
namespace DiscreteGroups.sglob.DzType
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
end DiscreteGroups.sglob.DzType
end


