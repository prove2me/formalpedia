-- Prove2me | Definitions.hex_50.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_OrbitOfAgree
-- name    : Development_DiscreteGroups_GlobalIrreducibility_OrbitOfAgree
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T20:42:00.514636+00:00
-- url     : https://prove2.me/theorems/5000c1c9-4489-5495-b9dd-0b6d6344346e
-- title:
--   Orbit Of Agree
-- statement:
--   Definitions and structural lemmas for Orbit Of Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OrbitOfAgree.lean

import Mathlib
import Definitions.hex_17.hex_59.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
namespace DiscreteGroups.sglob.DzType.Kon
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
end DiscreteGroups.sglob.DzType.Kon


