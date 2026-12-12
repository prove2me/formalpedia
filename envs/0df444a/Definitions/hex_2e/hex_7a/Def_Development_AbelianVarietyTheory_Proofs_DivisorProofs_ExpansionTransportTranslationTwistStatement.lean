-- Prove2me | Definitions.hex_2e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionTransportTranslationTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionTransportTranslationTwistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:34:34.430791+00:00
-- url     : https://prove2.me/theorems/2e7a38b7-6f4e-54ad-9c22-9ef37db0181c
-- title:
--   Expansion Transport Translation Twist Statement
-- statement:
--   Definitions and structural lemmas for Expansion Transport Translation Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionTransportTranslationTwistStatement.lean

import Mathlib
import Definitions.hex_eb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionTransportTranslationTwist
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


