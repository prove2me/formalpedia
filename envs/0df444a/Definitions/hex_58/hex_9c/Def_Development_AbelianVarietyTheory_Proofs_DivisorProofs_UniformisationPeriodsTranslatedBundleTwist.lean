-- Prove2me | Definitions.hex_58.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPeriodsTranslatedBundleTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPeriodsTranslatedBundleTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:47:32.198891+00:00
-- url     : https://prove2.me/theorems/589c9167-4247-5e08-97d5-e92da8a91a3a
-- title:
--   Uniformisation Periods Translated Bundle Twist
-- statement:
--   Definitions and structural lemmas for Uniformisation Periods Translated Bundle Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationPeriodsTranslatedBundleTwist.lean

import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_d9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateIntegralThetaExpansionByTwoTorsionStatement
import Definitions.hex_06.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiTwistedEqPsiMulCharacterOfPointStatement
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
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section


