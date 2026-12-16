-- Prove2me | Definitions.hex_ad.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPeriodsTranslatedBundleTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPeriodsTranslatedBundleTwistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:18:06.270326+00:00
-- url     : https://prove2.me/theorems/ad0e6ca8-6fd4-5687-ae4d-2bdc33dc7048
-- title:
--   Uniformisation Periods Translated Bundle Twist Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Periods Translated Bundle Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationPeriodsTranslatedBundleTwistStatement.lean

import Mathlib
import Definitions.hex_58.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPeriodsTranslatedBundleTwist
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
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


