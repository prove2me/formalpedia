-- Prove2me | Definitions.hex_17.hex_59.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic
-- name    : Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T19:03:01.852239+00:00
-- url     : https://prove2.me/theorems/1759f7c3-bf0b-5159-9b2a-768e23bb987d
-- title:
--   Exists Elliptic
-- statement:
--   Definitions and structural lemmas for Exists Elliptic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsElliptic.lean

import Mathlib
import Definitions.hex_eb.hex_de.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
open scoped IntermediateField
noncomputable section
namespace DiscreteGroups.sglob.DzType.Kon
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
end DiscreteGroups.sglob.DzType.Kon


