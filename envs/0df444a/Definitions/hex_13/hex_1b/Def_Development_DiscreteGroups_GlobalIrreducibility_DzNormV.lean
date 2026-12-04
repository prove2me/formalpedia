-- Prove2me | Definitions.hex_13.hex_1b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzNormV
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzNormV
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:52:19.634788+00:00
-- url     : https://prove2.me/theorems/131b6344-e8db-5285-878a-4f49d350dae4
-- title:
--   Dz Norm V
-- statement:
--   Definitions and structural lemmas for Dz Norm V, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzNormV.lean

import Mathlib
import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Filter Topology
set_option linter.all false
noncomputable section
namespace DiscreteGroups.sglob.DzType
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (g : ℕ) [hg : Fact g.Prime]
end DiscreteGroups.sglob.DzType
end


