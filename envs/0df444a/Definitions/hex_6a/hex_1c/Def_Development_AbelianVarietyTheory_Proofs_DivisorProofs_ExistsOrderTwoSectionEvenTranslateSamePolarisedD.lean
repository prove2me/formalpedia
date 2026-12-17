-- Prove2me | Definitions.hex_6a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoSectionEvenTranslateSamePolarisedD
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoSectionEvenTranslateSamePolarisedD
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:08:09.660233+00:00
-- url     : https://prove2.me/theorems/6a1ca957-8b0e-58bb-a2a3-71e845b55378
-- title:
--   Exists Order Two Section Even Translate Same Polarised D
-- statement:
--   Definitions and structural lemmas for Exists Order Two Section Even Translate Same Polarised D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoSectionEvenTranslateSamePolarisedD.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_40.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoSectionTranslateRefinementStatement
import Definitions.hex_76.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalSymmetricBundleTranslateOrderTwStatement
import Definitions.hex_9d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalPolarisationGenericFibreTwoTorsioStatement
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
namespace GlobalTheory.MumTwist
end GlobalTheory.MumTwist


