-- Prove2me | Definitions.hex_e5.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzStickValOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:37:17.90843+00:00
-- url     : https://prove2.me/theorems/e508e275-4f73-58bb-97ba-604cfd6e2fd7
-- title:
--   Dz Stick Val One
-- statement:
--   Definitions and structural lemmas for Dz Stick Val One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValOne.lean

import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace DiscreteGroups.sglob.Stick
open IsDedekindDomain
namespace GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
end GSDatum
end DiscreteGroups.sglob.Stick


