-- Prove2me | Definitions.hex_eb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionTransportTranslationTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionTransportTranslationTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:58:44.753137+00:00
-- url     : https://prove2.me/theorems/eb1bc855-437b-5443-b023-421508ba5e05
-- title:
--   Expansion Transport Translation Twist
-- statement:
--   Definitions and structural lemmas for Expansion Transport Translation Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionTransportTranslationTwist.lean

import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
namespace GlobalTheory.TwistedExpTransport
end GlobalTheory.TwistedExpTransport


