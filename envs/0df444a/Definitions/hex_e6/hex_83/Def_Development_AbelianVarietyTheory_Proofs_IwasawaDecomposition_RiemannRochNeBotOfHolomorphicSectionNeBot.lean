-- Prove2me | Definitions.hex_e6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRochNeBotOfHolomorphicSectionNeBot
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannRochNeBotOfHolomorphicSectionNeBot
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:51:17.304558+00:00
-- url     : https://prove2.me/theorems/e683f87b-c537-548d-b30a-5905c436606c
-- title:
--   Riemann Roch Ne Bot Of Holomorphic Section Ne Bot
-- statement:
--   Definitions and structural lemmas for Riemann Roch Ne Bot Of Holomorphic Section Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RiemannRochNeBotOfHolomorphicSectionNeBot.lean

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
namespace GlobalTheory.ShFam.Hor
end GlobalTheory.ShFam.Hor


