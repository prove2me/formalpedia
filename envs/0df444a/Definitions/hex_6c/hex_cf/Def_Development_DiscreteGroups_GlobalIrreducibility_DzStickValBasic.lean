-- Prove2me | Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:26:48.114401+00:00
-- url     : https://prove2.me/theorems/6ccfddf1-5161-58b3-9d3b-fb192271c35f
-- title:
--   Dz Stick Val Basic
-- statement:
--   Definitions and structural lemmas for Dz Stick Val Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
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


