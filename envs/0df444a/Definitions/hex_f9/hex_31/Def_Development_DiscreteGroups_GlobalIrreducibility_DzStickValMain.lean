-- Prove2me | Definitions.hex_f9.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzStickValMain
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:55:54.860135+00:00
-- url     : https://prove2.me/theorems/f9317743-853a-5f3f-8a39-bf20e3c003c4
-- title:
--   Dz Stick Val Main
-- statement:
--   Definitions and structural lemmas for Dz Stick Val Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValMain.lean

import Definitions.hex_d5.hex_98.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValSub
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


