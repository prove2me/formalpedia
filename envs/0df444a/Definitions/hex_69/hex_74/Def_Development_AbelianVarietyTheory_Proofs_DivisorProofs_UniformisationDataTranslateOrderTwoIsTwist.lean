-- Prove2me | Definitions.hex_69.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDataTranslateOrderTwoIsTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDataTranslateOrderTwoIsTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:47:07.33604+00:00
-- url     : https://prove2.me/theorems/6974e373-9d37-5c8e-a701-2d0bcdbaa0cd
-- title:
--   Uniformisation Data Translate Order Two Is Twist
-- statement:
--   Definitions and structural lemmas for Uniformisation Data Translate Order Two Is Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationDataTranslateOrderTwoIsTwist.lean

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIsoOfTwoUniformisationsStatement
import Definitions.hex_9b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisationTranslateOrderTwoStatement
import Definitions.hex_1b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationsTranslationPeriodMapsCorrespondStatement
import Definitions.hex_ad.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPeriodsTranslatedBundleTwistStatement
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
namespace GlobalTheory.MumCmp
end GlobalTheory.MumCmp


